---
problem: pir-coded-collusion-capacity
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an independent adversarial referee report on
[2026-12-06-claude-opus-5-5-subfield-scheme-8-13.md](2026-12-06-claude-opus-5-5-subfield-scheme-8-13.md).
That attempt claims that $C(4,2,2,2)=8/13$ for $(N,K,T,M)=(4,2,2,2)$, using an $\mathbb F_2$-linear scheme on $\mathbb F_4$ storage $(a,b,a+b,a+\omega b)$.

**The main claim survives.**
- I wrote a new checker from the attempt's tables and prose alone. It confirms every property exhaustively over all $194\,400$ seeds and both demands: zero-error decoding, perfect 2-privacy for all six pairs and all four singletons, and answer sizes $3,3,3,4$ bits, giving rate $8/13$.
- The scheme is a valid instance of the frozen `HasMDSTPIRRate` model and of Sun–Jafar's model.
- Sun–Jafar's Theorem 4 bound of $8/13$ applies to both models.
- No field-linear converse covers the scheme.

**Two corrections were made in place.**
- Claim 4's LP optimum comes from a floating-point solve. It was labelled an exact computation.
- The Full-Paper table called this "the first exact MDS-TPIR capacity with $K,T\ge2$ at finite $M$". That is false: Sun–Jafar Theorem 3 and their §7.1.2 already settle such points, although only in the regime $N<K+T$.

## Approach

1. Rebuild the scheme from the description and verify it with no shared code.
2. Test the checker's sensitivity with mutations that ought to fail.
3. Read the primary sources from arXiv:
   - Sun–Jafar, arXiv:1701.07807v2: §2, Theorems 1–4, §7.4.1, §7.5;
   - Sun–Tao–Xu–Zhang, arXiv:2603.10769v1: §VI.A;
   - Holzbaur et al., arXiv:1903.12552v7: Definitions 1–2;
   - the abstract of Sun–Zhang, arXiv:2610.37412v1.
4. Compare the scheme with the frozen Lean statement and with the model of the Note `paper/mds-tpir-asymptotic-capacity/main.tex`.
5. Unfold every theorem of `MdsPirSubfieldScheme.lean`.

## Claims

Verdicts on the attempt's claims, numbered as in that file:

1. **[proved]** *Claim 1 (scheme): CONFIRMED.* My checker `code/referee_8_13_independent.py` runs in 18 s and finds:
   - 0 decoding failures out of $2\times194\,400$;
   - identical view multisets under both demands for all 6 pairs and all 4 singletons;
   - a total answer dimension of exactly 13 for every seed, giving rate $8/13$;
   - 0 wrong decodes in 300 end-to-end trials that use direct server computation and an explicit decoder.
2. **[proved]** *Claim 2 ($C(4,2,2,2)=8/13$ in the frozen model and in Sun–Jafar's model): CONFIRMED.*
   - The converse is Sun–Jafar Theorem 4 at $K=2$, eq. (224). I read its proof. It uses only the independence assumptions (6)–(8) and (10)–(12), MDS (9), and privacy (13) through Lemma 5.
   - It allows $\epsilon$-error and expected download, so it covers zero-error fixed-download schemes over any alphabet.
   - Neither Lean nor this report formalizes the converse. It rests on the published theorem.
3. **[proved]** *Claim 3 (separation of field-linear and subfield-linear schemes): CONFIRMED, with a sourcing caveat.*
   - STXZ Theorem VI.5 defines linear schemes by matrices over $\mathbb F_q$. Its Lemma VI.2 uses scalars $a_{i,j},b_{i,j}\in\mathbb F_q^*$, so the result does not apply to $\mathbb F_2$-queries on $\mathbb F_4$ data.
   - Holzbaur et al. Definition 1 also takes query matrices over the storage field.
   - The $\mathbb F_4$-linear cap of $3/5$ rests on STXZ, which is an unrefereed v1 preprint. Sun–Jafar Theorem 2 covers only the code $(x,y,x+y,x+2y)$ over $\mathbb F_p$ with $p\ge3$.
4. **[proved]** *Claim 4 (the disguise): CONFIRMED for the stated templates; LP optimality is a GAP.*
   - Checked independently: $S_V=0$, $S_U=3$, and $(V_i,V_j)\sim(U_i,U_j)$ under $GL_2(\mathbb F_4)$ for all six pairs.
   - The statement that the maximum is *exactly* 3 is the output of a floating-point HiGHS solve (`linprog`, line 113 of the search script). There is no rational dual certificate. The attempt's label has been corrected.
   - The main result does not depend on this LP.
5. **[proved]** *Claim 5 (Lean certificates): CONFIRMED as finite certificates. The assembly is not formalized; see Details §3.*
6. *Claim 6* is labelled `[conjectural]`. Not assessed.
7. **[proved]** *The significance statement was WRONG and has been corrected.*
   - Sun–Jafar settle $(K,N,T,K_c)=(2,4,2,3)$ at $6/11$ (Theorem 3) and $(2,4,3,2)$ at $4/7$ (§7.1.2). Both are finite-$M$ capacities with code dimension $\ge2$ and $T\ge2$.
   - Both have $N<K+T$ in our notation.
   - The defensible statement is narrower: to our knowledge, this is the first exact finite-$M$ capacity with $K,T\ge2$ and all $T$-sets colluding in the regime $N\ge K+T$, which is the regime where the FGHK and star-product rates are non-trivial.

## Details

### 1. The independent checker

The script is `attempts/pir-coded-collusion-capacity/code/referee_8_13_independent.py`. Run it with `nice -n 10 python3 referee_8_13_independent.py`. It needs only the standard library.

**Construction.**
- $\mathbb F_4$ is built as $\mathbb F_2[x]/(x^2+x+1)$ by polynomial multiplication, and $\mathrm{Tr}\,z=z+z^2$ is computed directly.
- The storage is the frozen model's `stored j m l = Σ_r W m l r * G r j`, with $G$ columns $(1,0),(0,1),(1,1),(1,\omega)$.
- Templates come from the $V_n/U_n$ table. $R_n=\{(v,u):\lambda(v)=\mu(u)\}$ is built from the kernel flags $\ell_n,m_n$, and $R_4=V_4\oplus U_4$.
- Each flag is asserted to be a nonzero vector of its plane, and each $R_n$ is asserted closed under addition with $|R_n|=8$ or $16$.
- Queries for demand 1 are $\{(vg,uh)\}$. Queries for demand 2 are $\{(uh,vg)\}$, the file parts exchanged. The seed is uniform on $6\times GL_2(\mathbb F_4)^2$, and $|GL_2(\mathbb F_4)|=180$ is checked.

**Answers are deterministic.** A server bit is $\mathrm{Tr}(w\cdot s_n(W_1))+\mathrm{Tr}(w'\cdot s_n(W_2))$ on a canonical basis of the received subspace. It uses only server $n$'s share and the query.

**Linearity of the lift.** The lift to $\mathbb F_2^{16}$ is computed by evaluating on unit databases. It is then checked against direct evaluation on 2000 random databases.

**Correctness.** Zero error is equivalent to the 8 coordinate functionals of the demanded file lying in the $\mathbb F_2$-span of the downloaded functionals:
- answers are $\mathbb F_2$-linear in the database;
- a fixed combination then decodes every database;
- if some coordinate lies outside the span, two databases with the same answers differ in the demanded file.

This span test is run for every seed and both demands. The lift is also checked to be injective on each query space, so that the answer length is $\dim R_n$.

**Privacy.** For each subset $S$ with $|S|\in\{1,2\}$, the checker builds the multiset of tuples of canonical subspace encodings, a 256-bit membership mask, under each demand and compares them. This is exactly the frozen model's seed-count equality.

**Output.**
```
decoding failures: 0
view (0,)..(3,): equal; view (0,1),(0,2),(0,3),(1,2),(1,3),(2,3): equal
(distinct pair views 194400, except pairs {1,4},{3,4}: 97200)
rate: 8/13          end-to-end random trials: 300 wrong decodes: 0
ALL CHECKS PASS
```

**Sensitivity tests** (scratch script, not committed). Both tests import the checker:
- All four server *triples* fail privacy. This is expected for $T=2$, and it shows that the comparison can fail.
- Using template $t=0$ alone breaks privacy for pair $\{1,3\}$. This reproduces the attempt's Dead end 1.

**Agreement with Lean.** The Lean `template` lists, read as spans in the `w + 16 w'` encoding, equal my reconstruction from the markdown tables for all $6\times4$ entries. The prose description, the Python and the Lean data therefore describe the same scheme.

### 2. Model faithfulness

**Frozen `HasMDSTPIRRate`.** The model takes $F=\mathbb F_4$, $L=2$, $\texttt{numRand}=194\,400$ and $D=(8,8,8,16)$.
- The rate expression is $LK\log_2|F|/\sum\log_2D_j=8/13$.
- Storage must be linear over the *existentially chosen* field $F$ with an MDS generator. Here it is $\mathbb F_4$-linear and MDS.
- Answers may be arbitrary functions of the server's own storage and its query. No linearity of answers is required, so an $\mathbb F_2$-linear answer map is allowed.
- Privacy is the seed-count equality for every $|S|\le T$, which is what was checked.
- Correctness is required for every database and every seed, which the span criterion gives.
- The Note's model (§II of `main.tex`) is the same: arbitrary deterministic local answers and row-wise linear MDS storage over a chosen $\mathbb F_q$.

So there is no mismatch. The capacity is a supremum over fields, and the field may be chosen as $\mathbb F_4$.

**Sun–Jafar's model** (§2) uses messages of $L$ i.i.d. uniform symbols from $\mathbb F_p$, with $p$ prime.
- Storage need only satisfy the *information-theoretic* MDS conditions (8)–(9). No linearity is required.
- The rate is $L/D$, where $D$ is the expected download.
- With $p=2$ and $L=8$, each server stores 4 bits and any two shares determine the file. So the $\mathbb F_4$ code, read bitwise as a binary MDS array code, is admissible.
- Privacy (13) requires equality of the joint law of $(Q_T,A_T,G,W_T)$. Queries are independent of the files, and answers are functions of queries and storage, so query-law equality suffices. This is Lemma 5's argument.

**Where Theorem 2 stops.** Sun–Jafar Theorem 2 is the "linear capacity $3/5$" result. It is stated for the code $(x,y,x+y,x+2y)$ over $\mathbb F_p$, and its proof uses that the coefficient $2$ is a scalar commuting with the query matrices. In the scheme, server 4's coefficient is the $2\times2$ binary matrix of multiplication by $\omega$ on bit-pairs. That matrix does not commute with general $\mathbb F_2$ query matrices. This is exactly the step the coset-rigidity attempt isolated. There is no contradiction.

**Does Theorem 4 apply?** Yes. The chain (209)–(224) is entropic and uses MDS only through Lemma 6 and the conditioning step before (218). Conditioned on $W_{*1}$, servers 2–4 form a replicated TPIR instance. That step holds for any information-theoretic MDS storage and any $p$. Units are $p$-ary symbols with $p=2$. $\epsilon$-error with expected download contains zero-error with fixed download.

### 3. Lean module `lean/InfoTheory/PaperProofs/MdsPirSubfieldScheme.lean`

I unfolded all eight theorems. They are `decide +kernel` evaluations of Boolean list predicates on a `Nat` encoding:

| Theorem | What it actually states | Verdict |
|---|---|---|
| `pairing_add_left`, `pairing_nondeg` | The trace pairing is additive in the functional, and the four unit functionals separate $\mathbb F_4^2$. | Matches the docstring. |
| `lift_correct` | $\langle w,\mathrm{share}_n(a,b)\rangle=\mathrm{fileEval}(\mathrm{lift}_n w)(a,b)$ for all $n,w,a,b$. | Matches. |
| `glF4_length`, `gl_commutes_tau`, `lift_equivariant` | $|GL_2(\mathbb F_4)|=180$; each element is injective and commutes with $\omega\cdot$; lift is equivariant. | Matches. |
| `decoders_ok` | For each template with $g=h=I$, demand 1: generator counts are $[3,3,3,4]$, and explicit XOR selections give each of the 8 unit file-1 functionals. | Matches, for **base templates and demand 1 only**. |
| `privacy_certs` | Per pair: $\pi$ is a permutation of $\{0..5\}$; $g^*,h^*\in GL_2$; and $\mathrm{span}(\mathrm{swap}\,R^t_n)=\mathrm{span}(\Phi_{g^*,h^*}R^{\pi t}_n)$ for both servers of the pair, with the *same* $(g^*,h^*)$, for every $t$. | Matches the docstring. |

The privacy certificate is a **pointwise equality of subspaces under a seed bijection**. It is not a statement about distributions. Equality of view distributions follows from the hand argument in the attempt.

**Checking that argument.**
- The action is on the right, so $\Phi_{h,g}\Phi_{g^*,h^*}=\Phi_{g^*h,\,h^*g}$, and $(t,g,h)\mapsto(\pi t,g^*h,h^*g)$ is a bijection of the seed set.
- The demand-2 pair view of a seed equals the demand-1 pair view of its image.
- I checked this argument by hand. The exhaustive count above confirms its conclusion independently.

**Unformalized.**
1. The extension of `decoders_ok` to all seeds, through `lift_equivariant`, and to demand 2, through the file-swap symmetry.
2. The passage from `privacy_certs` to seed-count equality, the bijection argument.
3. Encoding subspaces as `Fin Q`, choosing canonical bases, and building a `Field` instance on $\mathbb F_4$, for example `GaloisField 2 2` with an explicit isomorphism to the code table.
4. The resulting term of `HasMDSTPIRRate F₄ 4 2 2 2 (8/13)`, and from it `8/13 ≤ mdsTPirCapacity 4 2 2 2`.
5. The converse `mdsTPirCapacity 4 2 2 2 ≤ 8/13`, which is Sun–Jafar Theorem 4 and is cited.

The attempt states items 1–4 accurately as not yet formalized.

### 4. Literature

**Search queries** (2026-12-06):
- "MDS-TPIR capacity (2,4,2,2) 8/13 colluding servers information theoretic capacity settled", extended mode;
- "private information retrieval MDS coded colluding servers scheme exceeds linear capacity 3/5 subfield linear array code nonlinear", extended mode.

**Results.**
- No scheme above $3/5$ for $(4,2,2,2)$ under full 2-collusion was found. No subfield-linear MDS-TPIR construction and no settlement of $C(4,2,2,2)$ were found.
- STXZ (arXiv:2603.10769v1, March 2026) proves the $\mathbb F_q$-linear capacity $\frac{N^2-N}{N^2+2N-4}$, which is $3/5$ at $N=4$. It proves $8/13$ only for cyclically adjacent collusion (Theorem VI.6: $NK/(NK+K^2+1)$).
- Holzbaur et al. (arXiv:1903.12552v7, IEEE T-IT 2022) restrict to storage-field-linear, full support-rank schemes, giving $4/7$ here. Their §VII assumes explicitly that "files and responses are over the same field".
- Sun–Zhang (arXiv:2610.37412v1, October 2026) is again restricted to linear, full support-rank schemes, giving $4/7$.

The novelty claim stands, as far as these searches and sources reach.

## Verification

- **Re-run checker:** `nice -n 10 python3 attempts/pir-coded-collusion-capacity/code/referee_8_13_independent.py` → `ALL CHECKS PASS`.
- **Search script:** I re-ran `code/f2_over_f4_scheme_search.py` (7 s). It reproduces `max E[S] = 3.0`, 378 decodable flag choices, and a 6-point privacy-LP vertex. The optimum value is floating-point.
- **Lean build:** the orchestrator reported that `lake build` and `leanchecker` pass. I did not edit or rebuild Lean.
- **Action on the attempt:** status moved to `community-reviewed`. Claim 4's label and the significance row were corrected in place, and a review note was added to its Verification section.

## Full-Paper verdict: Note + this result

Scores use the four axes of `paper/MANUSCRIPT_STANDARDS.md` §1.5, assessed frankly.

| Axis | Score | Reason |
|---|---|---|
| Correctness | 5 for the scheme, as a finite exact computation | Not yet Lean-assembled. |
| Novelty | 5 | It settles a capacity that a T-IT paper left open, and it is the first demonstration that the published "linear capacity" depends on the field of linearity. |
| Significance | 4 (borderline) | This is the canonical counterexample point, and it reframes three linear converses. But it is one parameter point found by search, and the asymptotic Note shares the setting but no technique. |
| Exposition | — | Not written. |

**Verdict.** A combined Full Paper is plausible but **not ready**. Today the subfield result would clear the Note bar by itself. It reaches the Full-Paper bar only with the items below.

**What a Full Paper still needs:**
1. **Lean gate.** One of:
   - (a) a Lean term `HasMDSTPIRRate F₄ 4 2 2 2 (8/13)` assembling `decoders_ok`, `privacy_certs` and `lift_equivariant` with a real `Field` instance;
   - (b) at minimum, a theorem labelled `NUMERIC` with the exhaustive script.

   Option (a) is clearly feasible and strongly preferred. The capacity equality should then cite Sun–Jafar Theorem 4 as `CITED`.
2. **A principled construction and proof.** Replace the searched tables by a structural description: the twisted pair disguise, why pairs see equal $GL_2(\mathbb F_4)$-orbits, and why the triple carries 3 redundancies. Give a human-checkable privacy proof via the seed bijection.
3. **Generality.** Give at least one family or second parameter point:
   - beat $\frac{N^2-N}{N^2+2N-4}$ for $(2,N,2,2)$ with $N\ge5$; or
   - match a Sun–Jafar recursive bound for $M\ge3$.

   Otherwise the "single point by search" objection stands.
4. **A self-contained separation.** The $\mathbb F_4$-linear $3/5$ cap currently rests on the unrefereed STXZ v1. Either reprove it, which takes a short proof, or cite it as a preprint and phrase the separation accordingly.
5. **Correct prior-art positioning.**
   - Sun–Jafar Theorem 3 and §7.1.2 already give exact finite-$M$ capacities with $K,T\ge2$ when $N<K+T$.
   - Explain why Theorem 2 is not contradicted: the code is scalar there and an array code here.
   - Compare with STXZ Theorem VI.6, where $8/13$ is achieved for cyclic collusion.
6. **Unity.** The asymptotic and finite-$M$ parts need a shared narrative or technique. Otherwise the subfield scheme is better as a standalone Note.

## Dead ends

None. No attack broke the scheme.
- Alternative readings of the demand-2 rule and the seed law were considered. The prose admits only one reading, and that reading passes.
- Triple collusion fails, as it must for $T=2$.

## References

- [2026-12-06-claude-opus-5-5-subfield-scheme-8-13.md](2026-12-06-claude-opus-5-5-subfield-scheme-8-13.md): the claim under review.
- [2026-12-06-claude-opus-5-5-coset-rigidity.md](2026-12-06-claude-opus-5-5-coset-rigidity.md).
- H. Sun and S. A. Jafar, "Private information retrieval from MDS coded data with colluding servers: Settling a conjecture by Freij-Hollanti et al.," *IEEE Trans. Inf. Theory* 64(2), 2018. Read: [arXiv:1701.07807v2](https://arxiv.org/abs/1701.07807), §2, Theorems 1–4, eqs. (204)–(224), §7.5.
- R. Sun, R. Tao, J. Xu and Y. Zhang, "A disguise-and-squeeze PIR scheme for the MDS-TPIR setting and beyond," [arXiv:2603.10769v1](https://arxiv.org/abs/2603.10769). Read: §VI.A, Lemmas VI.1–VI.2, Theorems VI.5–VI.6, §VIII.
- L. Holzbaur, R. Freij-Hollanti, J. Li and C. Hollanti, "Toward the capacity of private information retrieval from coded and colluding servers," *IEEE Trans. Inf. Theory* 68(1), 2022. Read: [arXiv:1903.12552v7](https://arxiv.org/abs/1903.12552), Definitions 1–2.
- R. Sun and Y. Zhang, [arXiv:2610.37412v1](https://arxiv.org/abs/2610.37412). Read: abstract.
- Code: `code/referee_8_13_independent.py`, which is new and independent.
