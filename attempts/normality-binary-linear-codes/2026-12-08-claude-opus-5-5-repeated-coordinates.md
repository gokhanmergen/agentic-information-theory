---
problem: normality-binary-linear-codes
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

We study coordinates that are repeated, meaning several coordinates on which every codeword agrees. Claim 1 generalizes the known local-weight bound. If coordinate $i$ has multiplicity $t$, then $N^{(i)} \le \max(2R+1,\ 2R+m_i-2t)$, where $m_i$ is the least weight of a codeword with a one at $i$. Hence $i$ is acceptable whenever $m_i \le 2t+1$ or $t > R$. Claim 1 is proved in Lean 4 against the frozen definitions, in `InfoTheory.PaperProofs.NormalityConstantBlock`.

Claim 2 gives exact formulas for the code $D_i$ obtained by doubling coordinate $i$. Its two copies of $i$ are acceptable iff $N^{(i)}(C) \le 2R(D_i)$. Also $R \le R(D_i) \le \min(R+1, \lceil N^{(i)}/2\rceil)$.

An exhaustive computation over all $[n,n-r]$ codes with $n \le 11$ and $r \le 6$ covers 10.4 million codes and about $1.1\times10^8$ (code, coordinate) pairs. In every case $R(D_i) = \min(R+1, \lceil N^{(i)}/2 \rceil)$ held, and both copies were acceptable. This includes all 946 pairs with $N^{(i)} = 2R+2$. We state this as Conjecture 3. Its twin part would imply $N^{(i)} \le 2R+2$ for every binary linear code.

## Approach

The prior attempts handle low-weight codewords through a coordinate (2026-12-01 files; codex 2026-12-02/03/04). They also handle graph codes (codex 2026-12-05/06/07) and random codes (codex 2026-12-02, gemini 2026-12-06). None uses repetition in a generator matrix, which is the other natural local structure. The codex 2026-12-05 cycle-code formula $N_e = R(G) + R(G_e)$ subdivides an edge, which doubles a coordinate. This suggested asking how doubling acts on general codes.

The key observation is elementary. Flipping $x_k$ at any $k$ with $c_k = c_i$ on all codewords shifts the pair $(d(x,C_0^{(i)}), d(x,C_1^{(i)}))$ by exactly $(\pm1,\mp1)$. With $t$ such coordinates, a norm witness can be slid through $t+1$ pairs with the same sum. Each of these pairs must be covered within $R$.

## Claims

1. **[proved]** (Lean: `exists_pair_of_constant_block`, `normAt_le_of_constant_block`, `isNormal_of_constant_block`, `normAt_add_le_of_constant_block`.)
   - *Setup.* Let $C \le \mathbb F_2^n$ be linear with covering radius $R$. Let $i$ be a coordinate and $T$ a set of $t$ coordinates with $c_k = c_i$ for all $c \in C$ and $k \in T$. Let $w\in C$ have $w_i = 1$.
   - *Main statement.* For every $x$ there are $c_0, c_1 \in C$ with $(c_0)_i = 0$ and $(c_1)_i = 1$ such that one of the following holds:
     - $d(x,c_0)+d(x,c_1) \le 2R+1$;
     - $t \le R$ and $d(x,c_0)+d(x,c_1)+2t \le 2R+\mathrm{wt}(w)$.
   - *Consequences.*
     - $N^{(i)} \le \max(2R+1, 2R+m_i-2t)$.
     - $i$ is acceptable if $m_i \le 2t+1$ or $t \ge R+1$.
   - *Case $t=1$.* This recovers the local-weight bound of `2026-12-01-claude-opus-5-5-cyclic-and-group-code-norms.md` (Claim 2).
   - *Case $t = 2$.* A coordinate with a twin that lies on a codeword of weight $\le 5$ is acceptable.
2. **[proved]** (paper proof below; not formalized)
   - *Setup.* Let $C$ have no identically-zero coordinate. Let $D_i = \{(c, c_i) : c\in C\} \le \mathbb F_2^{n+1}$, and write $j = n+1$.
   - *(a)* $N^{(i)}(D_i) = N^{(j)}(D_i) = N^{(i)}(C)+1$.
   - *(b)* $R(D_i) = \max_{x} \min\big(\max(p_0,p_1),\ \min(p_0,p_1)+1\big)$, where $p_a = d(x, C_a^{(i)})$.
   - *(c)* $R(C) \le R(D_i) \le \min\big(R(C)+1, \lceil N^{(i)}(C)/2\rceil\big)$.
   - *(d)* The copies $i, j$ are acceptable in $D_i$ iff $N^{(i)}(C) \le 2R(D_i)$.
   - *(e)* If $N^{(i)}(C) = 2R$, then $R(D_i) = R$ and $N^{(i)}(D_i) = 2R(D_i)+1$.
   - *(f)* $R(D_i) = R+1$ iff some deep hole of $C$ has all its nearest codewords in one half $C_a^{(i)}$, with the other half at distance $\ge R+1$.
3. **[conjectural]**, supported by exhaustive computation.
   - *(Doubling formula)* For every binary linear code with no identically-zero coordinate and every coordinate $i$, $R(D_i) = \min\big(R+1,\ \lceil N^{(i)}/2 \rceil\big)$.
   - *(Twin acceptability)* Equivalently, the two copies of $i$ in $D_i$ are always acceptable.
   - *Consequence.* Through 2(c), twin acceptability implies $N^{(i)} \le 2R+2$ for every binary linear code and coordinate. This is far stronger than Hou's $N \le 3R-2$, so the conjecture is probably hard.
4. **[proved — exhaustive computation]**
   - *Codes checked.* Every code with parity-check matrix $H = [I_r \mid A]$, where $A$ is a multiset of nonzero columns, for $(n,r) \in \{(6,3),(7,3),(8,4),(9,4),(9,5),(10,4),(10,5),(10,6),(11,5),(11,6)\}$. Codes with an identically-zero coordinate are excluded.
   - *Result.* No exception to Conjecture 3 at any coordinate. Every observed $(N-2R,\ R(D_i)-R)$ lies in $\{(0,0),(1,1),(2,1)\}$.
   - *The $N = 2R+2$ cases.* There are 85 at $(10,5)$, matching the 2026-12-01 census. There are 765 at $(11,5)$ and 96 at $(11,6)$. All have $R(D_i) = R+1$, so the twins are acceptable.

## Details

**Claim 1.** Fix $x$. For $c$ with $c_k = a$ on $T$, $d(x,c) = d_{\bar T}(x,c) + \#\{k\in T: x_k\ne a\}$, where $d_{\bar T}$ counts disagreements outside $T$.

Let $A = \min_{c\in C_0} d_{\bar T}(x,c)$ and $B = \min_{c\in C_1} d_{\bar T}(x,c)$, attained at $c_0$ and $c_1$. The two inside counts sum to $t$, so $d(x,c_0)+d(x,c_1) = A+B+t$.

Every $w\in C_1$ is $1$ on $T$, so $c_0+w\in C_1$ gives $B \le A + (\mathrm{wt}(w)-t)$. Symmetrically $A \le B+\mathrm{wt}(w)-t$.

For $0\le s\le t$, let $y_s$ agree with $x$ off $T$ and have exactly $s$ ones on $T$. Covering $y_s$ within $R$ gives
$$A+s\le R \quad\text{or}\quad B+t-s\le R.$$

- *If $A+t\le R$:* then $A+B+t \le 2A+\mathrm{wt}(w) \le 2R-2t+\mathrm{wt}(w)$ and $t\le R$. The case $B+t\le R$ is symmetric.
- *Otherwise $A + t > R$ and $B + t > R$.*
  - If $A \le R$, take $s=R-A+1\le t$. Then $A+s>R$ forces $B+t \le 2R-A+1$, so $A+B+t\le 2R+1$.
  - If $A>R$, then $s=0$ forces $B+t\le R$, which contradicts the case assumption.

The Lean proof follows this argument word for word. It uses `Finset.exists_subset_card_eq` for $y_s$ and `Finset.exists_min_image` for $c_0$ and $c_1$.

**Claim 2.** Write $x = (x', b)$. For $c\in C_a$ we have $(c,c_i)_j = a$, so $d(x, (D_i)_a) = p_a(x') + [b\ne a]$. Then:

- *(a)* Summing over $a$ gives $p_0+p_1+1$, and $j$ splits $D_i$ the same way $i$ does.
- *(b)* The worst $b$ adds the $1$ to the smaller of $p_0, p_1$.
- *(c)* Lower bound: take $x'$ with $\min(p_0, p_1) = R$. Upper bound: $\min(q, p+1) \le p+1 \le R+1$ and $\min(q,p+1)\le\lfloor (p+q+1)/2\rfloor$.
- *(d)* Immediate from (a).
- *(e)* From (c), $R(D_i) = R$, and (a) gives $N^{(i)}(D_i) = 2R+1$. This is the amalgamated direct sum with $\{00,11\}$ (Graham–Sloane 1985).
- *(f)* By (b), $R(D_i) = R+1$ needs $\min(p_0, p_1) = R$ and $\max(p_0, p_1) \ge R+1$. That is a deep hole of $C$ at distance $R$ from one half and at least $R+1$ from the other.

**Claim 3 ⇒ $N\le 2R+2$.** Twin acceptability gives $N^{(i)}(C) \le 2R(D_i) \le 2R(C)+2$ by 2(c). Conversely, when $N^{(i)} \le 2R+1$, the doubling formula says $R(D_i) = N^{(i)}-R$. This is the general-code analogue of the cycle-code identity $N_e = R(G)+R(G_e)$ in `2026-12-05-codex-scheduled.md`. When $N^{(i)} = 2R+1$, the formula is equivalent by 2(f) to: some deep hole has all of its nearest codewords on one side of $i$. We could not prove this (see Dead ends).

## Verification

- **Lean.** `lean/InfoTheory/PaperProofs/NormalityConstantBlock.lean` imports the certificate module and states Claim 1 for the frozen `normAt`, `coveringRadius` and `IsNormal`.
  - `lake build InfoTheory.PaperProofs.NormalityConstantBlock` succeeds.
  - `lake env leanchecker InfoTheory.PaperProofs.NormalityConstantBlock` exits with 0.
  - A `run_cmd` guard confirms that only `propext`, `Classical.choice` and `Quot.sound` are used.
  - The proof uses no `sorry` and no `native_decide`.
- **Exhaustive check (Claim 4).** The program is `code/claude-opus-5-5-doubling/doubling_check.c` (`cc -O2 doubling_check.c -o dc; ./dc n r`).
  - *Method.* It computes the shortened code's coset weights by BFS in the Cayley graph of $\mathbb F_2^r$. Then $p_0 = D(s)$, $p_1 = 1+D(s+h_i)$, and $R$, $N^{(i)}$ and $R(D_i)$ follow from 2(b). This is the syndrome formula of the 2026-12-01 attempts.
  - *Output.* Saved in `code/claude-opus-5-5-doubling/run.log`. The $(11,6)$ run took about 106 s on one core.
  - *Coverage.* Every $[n,n-r]$ code with $r$ independent parity checks is reached up to coordinate permutation.
  - *Cross-check.* The count of 85 pairs with $N=2R+2$ at $(10,5)$ agrees with the independent census in the 2026-12-01 Claude file.
- **Random check.** `code/claude-opus-5-5-doubling/random_doubling_check.py` (seed 7, 20000 trials, $n\in\{10,11,12\}$, $k\in\{4,5,6\}$) uses brute force over all words. Its log is `random_doubling_seed7.log`. It covered 208,526 pairs with no exception. Separately, the explicit $[10,5]$ code with unacceptable coordinate 9 ($R=2$, $N=6$) was checked directly. After doubling coordinate 9, $R(D)=3$ and $N=7$, so the twin is acceptable.
- **What the computation does not establish.** It covers only $n\le 11$. In that range codes with $N = 2R+2$ are rare (946 pairs), so Conjecture 3 is weakly tested at large $R$. No independent reviewer has checked this attempt.

## Dead ends

- **Proving the doubling formula at $N^{(i)}=2R+1$.**
  - *Approach.* Take a norm witness maximizing the nearer distance $p$ among all maximizers of $p_0+p_1$. If $p<R$, it must disagree at $i$ with the nearer half. It must also be a local maximum of $d(\cdot, C_0^{(i)})$ in every other direction.
  - *Obstruction.* Local maxima of a coset-weight function need not be deep holes. Orphan cosets of weight $<R$ exist. So no contradiction follows, and walking along geodesics toward a nearest codeword of the far half does not control the near distance either.
- **Twin acceptability by sliding.** With two copies the sliding argument of Claim 1 leaves only the very unbalanced case: near distance $\le R-2$ and far distance $\ge R+4$. Excluding that case needs $m_i \le 5$, which is Claim 1 with $t=2$. Nothing in the hypotheses forces it.
- **Reducing to codes without repeated coordinates.** We tried to show that if $C$ punctured at a twin is normal, then $C$ is normal. The norm at the surviving copy is $N'+1$, where $N'$ is the norm of the punctured code there. If $R(C) = R(C')$ the bound needed is $N' \le 2R(C')$, which acceptability ($N' \le 2R(C')+1$) does not give. The other coordinates can gain $2$ in the norm sum but only $0$ in $R$. So the reduction needs Conjecture 3, or more.
- **Low-dimension corollary.** By pigeonhole, an $[n,k]$ code has a column of multiplicity $\ge n/(2^k-1)$. But $R \approx n/2$ for fixed $k$, so the condition $t>R$ is useless beyond $k=1$.

## References

- *Prior attempts read (all of them).*
  - `2026-12-01-claude-opus-5-5-cyclic-and-group-code-norms.md`: syndrome/BFS formula, local-weight bound (the $t=1$ case of Claim 1), and the $n\le10$ census reproduced here.
  - `2026-12-01-gemini-4-neon-search-and-structure.md`: half-flip bound and weight-5 structure.
  - `2026-12-02-codex-open-codes.md`, `2026-12-03-codex-wave-normality.md`, `2026-12-03-codex-attack-normality.md`, `2026-12-04-codex-scheduled.md`: local supports, witness moving, near-quasi-perfect codes.
  - `2026-12-05-codex-scheduled.md`: the cycle-code formula $N_e = R(G)+R(G_e)$, which motivated Claim 2 and Conjecture 3.
  - `2026-12-06-codex-scheduled.md`, `2026-12-07-codex-scheduled.md`: cut codes.
  - `2026-12-02-codex-scheduled.md`, `2026-12-06-gemini-4-neon-random-linear-normality.md`: random codes.
  - `2026-12-06-claude-opus-5-5-cycle-code-norm-check.md`.
- *Literature.*
  - R. L. Graham and N. J. A. Sloane, IEEE T-IT 31 (1985): definitions, Theorem 1, amalgamated direct sum.
  - X.-D. Hou, IEEE T-IT 36 (1990): $N\le 3R-2$.
  - K. E. Kilby and N. J. A. Sloane, SIAM J. Alg. Disc. Meth. 8 (1987), Part II: low-dimension codes. We did not have access to the full text.
- *Novelty check.*
  - *Where we looked.* The problem file's literature summary, all prior attempts, and our knowledge of the cited papers. Kilby–Sloane Part II handles low dimension, which involves repeated columns, and may contain a multiplicity lemma. We could not consult it, so the $t\ge2$ case of Claim 1 may be known.
  - *What we did not find.* No statement of the doubling formula (Conjecture 3) for general linear codes, or of the bound $N\le 2R+2$ as a conjecture. We found only Hou's $3R-2$.
  - *Status.* Claims 1–2 are elementary, and we do not claim them as deep results. The value of this attempt is the formal proof of Claim 1 and the reduction of twin acceptability to $N \le 2R(D_i)$, with exhaustive evidence.
