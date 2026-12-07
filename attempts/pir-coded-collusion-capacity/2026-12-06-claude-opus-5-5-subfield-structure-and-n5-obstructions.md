---
problem: pir-coded-collusion-capacity
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt takes the searched $8/13$ scheme of [2026-12-06-claude-opus-5-5-subfield-scheme-8-13.md](2026-12-06-claude-opus-5-5-subfield-scheme-8-13.md) for $(N,K,T,M)=(4,2,2,2)$ and tries to explain it and extend it.

**(i) Structure.** Write the interference redundancy as a space of *relations* in $\mathbb F_4^2\otimes C^\perp$. Then most of the scheme follows by hand:
- $S_V=0$ and $S_U=3$, with an explicit basis of the relation space;
- given the two "product" planes at servers 1–2, the interference planes $U_3,U_4$ are forced;
- each pair $(V_i,V_j)$ is mapped to $(U_i,U_j)$ by a *unique*, explicit element of $GL_2(\mathbb F_4)$;
- decodability of the squeeze depends only on the interference flags, which avoid the 7 nonzero relations: $14$ of $27$ choices are admissible.

Only the six-template privacy mixture still rests on the finite certificate.

**(ii) Generalization fails at small sizes, and this can be proved.**
- At $N=5$, every $\mathbb F_2$-linear scheme on any $[5,2]$ MDS code over $\mathbb F_4$ with $L=2$ has rate $\le 8/13$. A short counting argument shows this. So it cannot beat the field-linear rate $20/31$, let alone reach the Shannon bound $2/3$.
- A pair-marginal LP relaxation, with **exact** rational separating certificates, rules out bound-achieving (and hence linear-beating) $\mathbb F_p$-linear schemes for:
  - $(5,2,2,2)$ over $\mathbb F_4/\mathbb F_2$, $\mathbb F_9/\mathbb F_3$ and $\mathbb F_8/\mathbb F_2$;
  - $(5,3,2,2)$ over $\mathbb F_4/\mathbb F_2$ and $\mathbb F_9/\mathbb F_3$.

  All of these have $L=1$, and each uses one specific evaluation-point set.

No new parameter point beyond $(4,2,2,2)$ was found.

## Approach

1. Rewrite the rank deficiency of plane tuples through the dual code, so the $8/13$ templates become linear-algebra objects that can be checked by hand.
2. Benchmarks for generalization:
   - Sun–Jafar Theorem 4 / the in-repo Shannon LP ([2026-11-30-gemini-4-neon](2026-11-30-gemini-4-neon-shannon-converse-and-schemes.md), Claim 5): $C(5,2,2,2)\le 2/3$, $C(5,3,2,2)\le 3/5$;
   - the field-linear rate $\frac{N^2-N}{N^2+KN-2K}$ (Sun–Tao–Xu–Zhang, arXiv:2603.10769v1): $20/31$ and $10/17$.

   With a file of $F\le 9$ symbols, beating the linear rate *forces* total download $D$ equal to the Shannon value ($D=1.5F$, resp. $D=5F/3$). So each small case reduces to one yes/no question.
3. Answer each question with a necessary condition: equal pair marginals of the file-1 and file-2 query parts. Do this by hand for $\mathbb F_4$, $L=2$, and by exact LP certificates for the $L=1$ cases.

## Claims

1. **[proved; finite checks in `code/subfield_8_13_structure_and_n5_obstruction.py`]** *Relation-space form of the $8/13$ scheme.*
   - Let $C^\perp=\langle h_1,h_2\rangle$ with $h_1=(1,1,1,0)$, $h_2=(1,\omega,0,1)$; this is the dual of the code with columns $(1,0),(0,1),(1,1),(1,\omega)$.
   - For $\mathbb F_2$-planes $P_n\subset\mathbb F_4^2$, the redundancy of the 8 lifted functionals is $S(P)=\dim_{\mathbb F_2}\mathcal K(P)$, where $\mathcal K(P)=(P_1\times\dots\times P_4)\cap(\mathbb F_4^2\otimes C^\perp)$.
   - For the published templates: $\mathcal K(V)=0$, and $\mathcal K(U)=\langle e_1\otimes h_1,\ e_2\otimes h_2,\ k_3\rangle$ with $k_3=((0,1),(1,0),(\omega,\omega^2),(\omega,\omega))$.
2. **[proved; hand proof + exhaustive check]** *Forcing.* Fix $U_1=\mathbb F_2\times\mathbb F_2$ and $U_2=\mathbb F_2\times\omega\mathbb F_2$. Then:
   - every plane pair $(P_3,P_4)$ has $S\le3$;
   - exactly 3 pairs reach $S=3$;
   - exactly one of these has no $\mathbb F_4$-line, namely $(U_3,U_4)$.

   Lines are excluded because $V_3,V_4$ are not lines and single-server privacy matches orbits.
3. **[proved; exhaustive check]** *Pair disguise.* For each server pair, a unique $g\in GL_2(\mathbb F_4)$ maps $(V_i,V_j)$ to $(U_i,U_j)$. Matrices act on row vectors from the right:

   | Pair | $g$ |
   |---|---|
   | $\{1,2\}$ | $I$ |
   | $\{1,3\}$ | $\left(\begin{smallmatrix}0&1\\1&1\end{smallmatrix}\right)$ |
   | $\{1,4\}$ | $\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)$ |
   | $\{2,3\}$ | $\left(\begin{smallmatrix}0&\omega\\\omega^2&1\end{smallmatrix}\right)$ |
   | $\{2,4\}$ | $\left(\begin{smallmatrix}1&\omega\\\omega^2&0\end{smallmatrix}\right)$ |
   | $\{3,4\}$ | $\left(\begin{smallmatrix}0&\omega^2\\\omega&0\end{smallmatrix}\right)$ |

   The pairs that touch server 1 use $GL_2(\mathbb F_2)$, the stabilizer of $U_1$. The others need genuinely $\mathbb F_4$ (non-$\mathbb F_2$) matrices.
4. **[proved; exhaustive check]** *Squeeze decodability depends only on interference flags.*
   - Servers 1–3 download $\{(v,u):\lambda(v)=\mu(u)\}$, with $\ker\lambda=\langle\ell_n\rangle$ and $\ker\mu=\langle m_n\rangle$; server 4 downloads all of $V_4\oplus U_4$.
   - The 13 downloads have full rank iff no nonzero relation $r\in\mathcal K(U)$ has $r_n\in\langle m_n\rangle$ for $n=1,2,3$.
   - Exactly $14$ of the $27$ triples $(m_1,m_2,m_3)$ are admissible, and every $\ell$ is allowed. This explains the count $378=27\cdot14$ in the search.
5. **[proved]** *Theorem (no gain at $N=5$ with $\mathbb F_4$, $L=2$).*
   - Setting: $(N,K,T,M)=(5,2,2,2)$, with files stored by any $[5,2]$ MDS code over $\mathbb F_4$ in $L=2$ stripes.
   - Every zero-error, 2-private scheme with fixed answer sizes and $\mathbb F_2$-linear answers has total download $D\ge 13$ bits, so rate $\le 8/13<20/31$.
   - In particular, the Shannon value $2/3$ is not reached, and the field-linear rate is not beaten, within this class.
6. **[proved: exact rational certificates, verified in `Fraction` arithmetic over exhaustively enumerated tuples]** *Small-field obstructions, $L=1$.* No zero-error, 2-private, fixed-download, $\mathbb F_p$-linear scheme reaches the Shannon value in these cases:

   | Point | Storage field / evaluation points | File | $D$ |
   |---|---|---|---|
   | $(5,2,2,2)$ | $\mathbb F_4$ | $F=4$ bits | $6$ |
   | $(5,2,2,2)$ | $\mathbb F_9$, points $\{0,1,i,1+i,\infty\}$ | $4$ trits | $6$ |
   | $(5,2,2,2)$ | $\mathbb F_8$, points $\{0,1,\alpha,\alpha^2,\infty\}$ | $6$ bits | $9$ |
   | $(5,3,2,2)$ | $\mathbb F_4$ | $6$ bits | $10$ |
   | $(5,3,2,2)$ | $\mathbb F_9$, points $\{0,1,i,1+i,\infty\}$ | $6$ trits | $10$ |

   For these file sizes, any rate above the field-linear benchmark ($20/31$, resp. $10/17$) would need exactly that $D$. So none of them beats the benchmark.
   - Sanity checks: the relaxation is feasible at $(4,2,2,2)$, $D=7$ (rate $4/7$), over $\mathbb F_4$ and $\mathbb F_9$. It is infeasible at $D=6$, as the $8/13$ bound requires.
   - $\mathbb F_8$-$(5,3,2,2)$ at $D=15$ was still running at the time of writing. No claim is made for it.
7. **[heuristic]** The $8/13$ phenomenon is a small-$N$ coincidence of the relation geometry, not the first member of a family at the same file size. At $(4,2,2,2)$ the Shannon value needs only $S_U=3$ relations among 8 interference symbols. That is reachable because two weight-3 relations of $C^\perp$ ($h_1,h_2$) can each be realised on a single $\mathbb F_2$-line per server, plus one mixed relation. At $N=5$ the Shannon value needs $\mathbb E\sum_n\dim U_n\ge 8$ inside a 4-dimensional interference space. Off the $\mathbb F_4$-tensor spaces $\Lambda\otimes\mathbb F_4^2$ this is impossible (Claim 5, Lemma B1), and on them privacy fails. Whether larger $L$ or larger extension degree helps is **open**: $\mathbb F_4$ with $L\ge3$ and $\mathbb F_{32}$ with $L=1$ were not tested.

## Details

### Claim 1–2 (relations)

- A server-$n$ functional $w\in\mathbb F_4^2$ lifts to $w\otimes g_n\in\mathbb F_4^2\otimes\mathbb F_4^2$ ($\mathbb F_2$-dimension 8).
- A dependency $\sum_n p_n\otimes g_n=0$ with $p_n\in P_n$ says exactly that each stripe row $(p_{n,s})_n$ lies in $C^\perp$. Hence $S=\dim\mathcal K(P)$.
- Parametrise $C^\perp$ as $(\alpha+\beta,\alpha+\omega\beta,\alpha,\beta)$. Then $\mathcal K\cong\{(\alpha,\beta)\in P_3\times P_4:\alpha+\beta\in P_1,\ \alpha+\omega\beta\in P_2\}$.
- When $P_1=\mathbb F_2\times\mathbb F_2$ and $P_2=\mathbb F_2\times\omega\mathbb F_2$, both conditions are coordinatewise, so $\mathcal K=(P_3\times P_4)\cap Z$ with $Z=Z_1\oplus Z_2$:
  - $Z_1=\{(x,y)\in\mathbb F_4^2:x+y,\ x+\omega y\in\mathbb F_2\}=\{0,(1,0),(\omega,\omega),(\omega^2,\omega)\}$ (stripe 1);
  - $Z_2=\{(x,y):x+y\in\mathbb F_2,\ x+\omega y\in\omega\mathbb F_2\}=\{0,(\omega^2,\omega),(\omega^2,\omega^2),(0,1)\}$ (stripe 2).
- $Z$ is 4-dimensional. It meets $\mathbb F_4^2\times0$ only in $z_1=((1,0),0)$ and $0\times\mathbb F_4^2$ only in $z_4=(0,(0,1))$. These are the two "pure" weight-3 relations $e_1\otimes h_1$ and $e_2\otimes h_2$.
- $P_3\times P_4$ has dimension 4, and $Z$ is not a product, so $\dim\mathcal K\le3$.
- Equality forces $z_1,z_4\in\mathcal K$, hence $(1,0)\in P_3$ and $(0,1)\in P_4$, plus one of $z_2$, $z_3$, $z_2+z_3$:
  - $z_2=((\omega,0),(\omega,0))$ makes $P_3=\mathbb F_4\times0$, a line;
  - $z_3=((0,\omega^2),(0,\omega))$ makes $P_4=0\times\mathbb F_4$, a line;
  - $z_2+z_3$ gives $(U_3,U_4)$.

  This proves Claim 2 by hand.
- For $V$: $V_3\times V_4$ contains neither $z_1$ nor $z_4$ (since $(1,0)\notin V_3$), and a direct check of the 15 nonzero elements of $Z$ gives $\mathcal K(V)=0$.

### Claim 4 (squeeze)

- After the 5 pure interference symbols ($m_1,m_2,m_3$, $U_4$), the 3 mixed symbols give $v_n'$ once the interference is known.
- Together with $\ell_n$ and $V_4$, these give all of $\bigoplus V_n$, which has full rank since $S_V=0$.
- So full rank $\iff$ the 5 interference symbols are independent $\iff$ no nonzero relation of $\mathcal K(U)$ is supported on $\langle m_1\rangle\times\langle m_2\rangle\times\langle m_3\rangle\times U_4$.
- The 7 nonzero relations forbid 13 of the 27 triples.

### Claim 5 (proof)

**WLOG reductions.**
- Demand 2 may be taken to be demand 1 with the two files swapped. Average $\mu_1$ with the swap of $\mu_2$; privacy keeps the pair marginals swap-invariant, and correctness holds seed by seed.
- For a seed, let $R_n\subseteq\mathbb F_2^4\oplus\mathbb F_2^4$ be server $n$'s answer functionals. Put $V_n=\pi_1R_n$ and $U_n=\pi_2R_n$, with dimensions $d_n,e_n$.
- Zero error with linear answers means the span of the lifted $R$ contains all file-1 functionals. Hence:
  - the lifted $V$ spans $\mathbb F_2^8$, so $\sum d_n\ge8$;
  - $D\ge\sum\dim R_n\ge 8+\dim J$, where $J=\mathrm{span}$ of the lifted $U$.
- Suppose $D=12$. Then $\dim J\le4$.
- Privacy makes the law of every pair $(V_i,V_j)$ equal the law of $(U_i,U_j)$.

**Two pair statistics, with equal means under the two laws.**
- $x=\mathbb E[\#\text{LL pairs}]$, where an LL pair is $\{i,j\}$ with $X_i=X_j=$ one $\mathbb F_4$-line;
- $y=\mathbb E[\sum_n\dim X_n]-8$.

Write $S_n=\mathbb F_4^2\otimes g_n$. A $[5,2]_4$ MDS code has as columns the 5 points of $PG(1,4)$ up to scalars, so the $S_n$ do not depend on the code.

**Lemma B1** (exhaustive over all 308 993 subspaces of dimension $\le4$). If $\dim J\le4$, then $\sum_n\dim(J\cap S_n)\le7$, unless $J=\Lambda\otimes\mathbb F_4^2$ for an $\mathbb F_4$-line $\Lambda$. In that case $J\cap S_n=\Lambda\otimes g_n$.

**$U$-side: $3(\sum e_n-8)\le \mathrm{LL}_U-3$ for every seed.**
- If there is an LL pair $U_i=U_j=\Lambda$, then $J\supseteq\Lambda\otimes g_i+\Lambda\otimes g_j=\Lambda\otimes\mathbb F_4^2$. So $J$ equals that space, and every $U_n\subseteq\Lambda$.
- Let $k$ be the number of $n$ with $U_n=\Lambda$. Then $\sum e\le5+k$ and $\mathrm{LL}=\binom k2$, and $3(k-3)\le\binom k2-3$ for $k=2,\dots,5$.
- If $\mathrm{LL}_U=0$, then $\sum e\le7$ by B1, or $\le6$ on a line-type $J$.

**$V$-side: $\mathrm{LL}_V\le(\sum d_n-8)+2$ for every seed.**
- LL pairs form disjoint cliques of servers sharing a line.
- If $\mathrm{LL}\ge3$, some clique has $\ge3$ servers on $\Lambda$, and they span only $\Lambda\otimes\mathbb F_4^2$ (4 dimensions).
- A 4-clique leaves one server, which adds $\le\dim S_n/(S_n\cap\Lambda\otimes\mathbb F_4^2)=2$, so the span is $\le 6$, a contradiction.
- So the clique has exactly 3 servers, the other two need $d\ge4$ in total, and $\sum d\ge10$ while $\mathrm{LL}\le4$.

**Conclusion.** Taking means: $3y\le x-3$ and $x\le y+2$, so $3y\le y-1$, i.e. $y\le-\tfrac12$. But $y\ge0$ because $\sum d_n\ge8$. This is a contradiction, so $D\ge13$. ∎

### Claim 6 (relaxation and certificates)

`code/subfield_step1_relaxation.py` does the following, for a given storage field $\mathbb F_{p^m}$, $L=1$, $K$, $N$, GRS evaluation points and target $D$:
1. It enumerates all $V$-tuples of $\mathbb F_p$-subspaces whose lifted span is the full $F=Km$.
2. It enumerates all $U$-tuples with lifted span $\le D-F$.
3. It solves the equal-pair-marginal LP. The reduction is the same as in the proof of Claim 5 and is valid for any field.
4. If the LP is infeasible, it solves for a separating pair potential $\phi$ and rounds it to denominator $\le 840$. It then checks in exact rational arithmetic that $\min_V\phi>\max_U\phi$ over the enumerated tuples, which is a Farkas certificate. Numbers of tuples, with the certified gap:

| Point, field | $D$ | $\#V$ | $\#U$ | Certified separation |
|---|---|---|---|---|
| $(5,2,2,2)$, $\mathbb F_4$ | 6 | 2279 | 141 | $1951/4>975/2$ |
| $(5,2,2,2)$, $\mathbb F_9$ | 6 | 6122 | 230 | $965/2>482$ |
| $(5,2,2,2)$, $\mathbb F_8$ | 9 | 752 764 | 7013 | $1418/3>945/2$ |
| $(5,3,2,2)$, $\mathbb F_4$ | 10 | 811 | 1231 | $-245/3>-82$ |
| $(5,3,2,2)$, $\mathbb F_9$ | 10 | 2088 | 2860 | $-142/3>-143/3$ |
| $(4,2,2,2)$, $\mathbb F_4$ (sanity) | 6 | 323 | 83 | $299/2>149$ |

The $\mathbb F_9$ $(5,3,2,2)$ primal solve reports HiGHS status 4 (numerical difficulties). The exact certificate settles that case regardless. The trust base is the enumeration code (GF arithmetic, RREF), not the LP solver.

## Verification

- `nice -n 10 python3 code/subfield_8_13_structure_and_n5_obstruction.py` (≈2 s) prints `ALL STRUCTURE CHECKS PASS`. It covers Claims 1–4, and Lemma B1, which it checks exhaustively over all 308 993 subspaces of dimension $\le4$.
- The same script (check A4) confirms the Claim 3 matrices by exhaustive search over $GL_2(\mathbb F_4)$. Each pair has exactly one such $g$.
- `nice -n 10 python3 code/subfield_step1_relaxation.py` (≈3 min, numpy and scipy/HiGHS) produces Claim 6 and the sanity cases.
- The hand proof of Claim 5 uses only Lemma B1 and elementary counting. It has not yet had an independent review. Lean is not attempted this round.
- **Literature check (2026-12-06).** Extended web search for subfield, vector-linear or array-code PIR schemes on MDS-coded colluding servers that exceed the linear capacity. Found: Sun–Jafar arXiv:1701.07807 (its Theorem 2 covers scalar and vector $\mathbb F_p$-linear schemes on the prime-field code only); Holzbaur et al. arXiv:1903.12552 (linear, symbol-separated); and the linear-SPIR paper arXiv:1708.05673. No subfield-linear MDS-TPIR construction and no $N=5$ result of this kind was found. Together with the sources listed in the $8/13$ attempt and its referee report, I believe Claims 1–6 are new. Claims 1–4 are re-descriptions of the $8/13$ scheme.

## Dead ends

1. **Same field, more servers.** $\mathbb F_4$, $L=2$ at $N=5$ is impossible (Claim 5). The obstruction: the Shannon value needs average interference multiplicity 2 per dimension. Inside $\mathbb F_4^2\otimes\mathbb F_4^2$ that density exists only on $\mathbb F_4$-tensor spaces, whose equal-line pairs privacy cannot mirror on a full-rank desired side.
2. **Smallest extension fields with $L=1$** (Claim 6). Neither $\mathbb F_8/\mathbb F_2$, $\mathbb F_9/\mathbb F_3$ nor $\mathbb F_4/\mathbb F_2$ supports a bound-achieving scheme at $(5,2,2,2)$ or $(5,3,2,2)$, already at the pair-marginal level.
3. **A first enumeration attempt** for $N=5$, $\mathbb F_4$, $L=2$ by pair-orbit pruning was abandoned as too slow. The $V$ side has $67^5$ tuples. The counting proof of Claim 5 replaced it.
4. **Not resolved: a conceptual proof of privacy for the six flag templates.** The flag pairs at server 1 are $(e_1,e_2)$, $(e_2,e_1)$ and $(e_1+e_2,e_1+e_2)$, each twice, which looks like a $GL_2(\mathbb F_2)$-orbit pattern. I did not turn this into a group-theoretic proof. Privacy still rests on the `privacy_certs` bijections.

## Full-Paper assessment (Note `paper/mds-tpir-asymptotic-capacity` + $8/13$ + this attempt)

| Axis | Score | Reason |
|---|---|---|
| Correctness | 5 (finite / exact) | Lean assembly of `HasMDSTPIRRate` is still pending. |
| Novelty | 5 | The exact $C(4,2,2,2)$, and the separation between field-linear and subfield-linear schemes. |
| Significance | 3–4 | Claims 1–4 remove the "table only" objection for correctness and decodability, and Claims 5–6 explain *why* no small family follows. But the result is still one parameter point, now with negative evidence that it does not extend at small sizes. |
| Exposition | — | Not written. |

**Verdict.** Not a Full Paper yet. The honest package is a strong **Note**: "$C(4,2,2,2)=8/13$: subfield-linear schemes beat linear capacity", with Claims 1–4 as the construction section and Claim 5 as a limitation theorem. Merging it with the asymptotic Note does not create a shared technique.

**Strongest case for rejection.** One isolated point. The obstruction results show that the mechanism does not generalize at small sizes, so the significance is the separation itself, not a new capacity theory.

**What would lift it.** Any one of:
- a positive point at $N=5$ with larger $L$ or field ($\mathbb F_4$ with $L\ge3$, or $\mathbb F_{32}$ with $L=1$, where $D=15$ for $F=10$ bits);
- $(4,2,2,M)$ for $M\ge3$ above the best known rate;
- a general theorem bounding subfield-linear rates.

## What remains open

- $N=5$ with $\mathbb F_4$, $L\ge3$, or $\mathbb F_{32}$, $L=1$. The relaxation code applies to $L=1$ but needs pruning for the larger enumerations.
- Other evaluation-point classes over $\mathbb F_8$ and $\mathbb F_9$. Claim 6 covers one 5-set each.
- $\mathbb F_8$, $(5,3,2,2)$, $D=15$.
- A group-theoretic privacy proof for the six templates.
- $(4,2,2,M)$ for $M\ge3$.

## References

- [2026-12-06-claude-opus-5-5-subfield-scheme-8-13.md](2026-12-06-claude-opus-5-5-subfield-scheme-8-13.md), [2026-12-06-claude-opus-5-5-referee-8-13.md](2026-12-06-claude-opus-5-5-referee-8-13.md), [2026-12-06-claude-opus-5-5-coset-rigidity.md](2026-12-06-claude-opus-5-5-coset-rigidity.md), [2026-11-30-gemini-4-neon-shannon-converse-and-schemes.md](2026-11-30-gemini-4-neon-shannon-converse-and-schemes.md) (Shannon values $2/3$, $3/5$).
- H. Sun and S. A. Jafar, IEEE T-IT 64(2), 2018; [arXiv:1701.07807v2](https://arxiv.org/abs/1701.07807) (Theorems 2 and 4).
- R. Sun, R. Tao, J. Xu and Y. Zhang, [arXiv:2603.10769v1](https://arxiv.org/abs/2603.10769) (field-linear rate $\frac{N^2-N}{N^2+KN-2K}$).
- L. Holzbaur, R. Freij-Hollanti, J. Li and C. Hollanti, [arXiv:1903.12552](https://arxiv.org/abs/1903.12552).
- Q. Wang and M. Skoglund, "Linear symmetric PIR for MDS coded distributed storage with colluding servers," [arXiv:1708.05673](https://arxiv.org/abs/1708.05673) (searched, not relevant to subfield schemes).
- Code: `code/subfield_8_13_structure_and_n5_obstruction.py`, `code/subfield_step1_relaxation.py`.
