---
problem: pir-coded-collusion-capacity
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: community-reviewed
---

## Summary

The two-file gap $3/5\le C(4,2,2,2)\le 8/13$, open since Sun and Jafar (2018, §7.5), is closed: **$C(4,2,2,2)=8/13$**. The lower bound is an explicit scheme. It stores files with the $\mathbb F_4$ code $(a,b,a+b,a+\omega b)$, and its queries and answers are $\mathbb F_2$-linear but not $\mathbb F_4$-linear. It is zero-error and perfectly 2-private, with fixed answer sizes of $3,3,3,4$ bits for an 8-bit file. The upper bound is Sun–Jafar's information-theoretic Theorem 4, which the in-repo Shannon LP reproduces in the frozen model. Correctness and privacy are checked by two independent exhaustive exact enumerations over all 194 400 seeds. A Lean module kernel-checks the finite certificates behind both properties. Since every storage-field-linear scheme is capped at $3/5$ (Sun–Jafar Theorem 2; Sun–Tao–Xu–Zhang Theorem VI.5), this gives a strict separation between field-linear and subfield-linear MDS-TPIR. It confirms Claim 6 of the [coset-rigidity attempt](2026-12-06-claude-opus-5-5-coset-rigidity.md) in its strong form, $C=8/13$.

## Approach

The [coset-rigidity attempt](2026-12-06-claude-opus-5-5-coset-rigidity.md) located the whole $3/5$ vs $8/13$ gap in the one step of the linear converse that treats the code coefficient as a scalar. It suggested schemes linear over a proper subfield. The obstacle it recorded was the randomisation. Privacy uses a random change of basis, which must commute with $\Omega=\omega\cdot$. That restricts it to $GL_L(\mathbb F_4)$, and it seemed to force $\mathbb F_4$-linearity back.

The resolution is that $GL_L(\mathbb F_4)$-invariance is harmless. Averaging over the group is without loss of generality, but the individual query vectors stay $\mathbb F_2$-subspaces, not $\mathbb F_4$-subspaces. For such subspaces the $GL_2(\mathbb F_4)$-orbit of a *pair* of query planes carries more invariants than the intersection dimension, e.g. $\dim(P\cap\omega Q)$ and $\dim(P\cap\omega^2Q)$. A *triple* relation that makes interference redundant is invisible to every pair. With $L=2$ the search space is finite, so I solved it exactly in two steps:

1. Choose the per-file query planes $V_n$ (desired file) and $U_n$ (interference).
2. Choose how each server compresses $V_n\oplus U_n$ into its download (the "squeeze").

Both steps are LPs over group orbits, solved exactly.

## Claims

1. **[proved: exhaustive exact verification; finite core kernel-checked in Lean]** *Scheme.* Take $\mathbb F=\mathbb F_4$, $L=2$, $K=2$, $M=2$ and generator columns $(1,0),(0,1),(1,1),(1,\omega)$. There are queries, answers and decoders with:
   - $194\,400$ equiprobable seeds;
   - answer alphabets $D=(8,8,8,16)$;
   - zero-error decoding of the demanded file for every database, seed and demand;
   - identical seed counts for every observed query pair on every pair of servers, for both demands.

   The rate is $\frac{L K\log_2 4}{\sum_j\log_2 D_j}=\frac{8}{13}$. In the catalog's notation this is `HasMDSTPIRRate F₄ 4 2 2 2 (8/13)`. That predicate itself is *not* formalized; see Verification.
2. **[proved]** $C(4,2,2,2)=8/13$ in the frozen model, where $C$ is `mdsTPirCapacity 4 2 2 2`.
   - The lower bound is Claim 1.
   - The upper bound is Sun–Jafar Theorem 4 at $K=2$ (their eq. (224); arXiv:1701.07807v2). It is entropic, uses only the MDS property, and holds for expected and hence for fixed download. The in-repo exact Shannon LP reproduces it in the frozen model: Claim 5 of [2026-11-30-gemini-4-neon](2026-11-30-gemini-4-neon-shannon-converse-and-schemes.md).
   - The scheme also fits Sun–Jafar's own model. That model requires only information-theoretic MDS storage (their eqs. (8)–(9)), with $p=2$ units: an 8-bit message and 4 bits per server. So it settles the question their §7.5 leaves open: "the information theoretic capacity remains open".
3. **[proved]** *Separation of linearity notions.*
   - The capacity over schemes that are linear over the storage field is $3/5$ for this parameter point. Sun–Jafar Theorem 2 proves this for the prime-field code $(x,y,x+y,x+2y)$. Sun–Tao–Xu–Zhang Theorem VI.5 (arXiv:2603.10769v1) proves it for $\mathbb F_q$-linear schemes over any $[N,2]$ MDS code over $\mathbb F_q$. Their Lemma VI.2 writes $W_{2i}=a_{i,j}W_{21}+b_{i,j}W_{2j}$ with $a_{i,j},b_{i,j}\in\mathbb F_q^*$ and uses that the query spaces are $\mathbb F_q$-spaces.
   - The scheme of Claim 1 is $\mathbb F_2$-linear but not $\mathbb F_4$-linear, and achieves $8/13>3/5$. So "linear capacity" depends on the field of linearity.
   - Equivalently, $\mathbb F_2$-linear schemes on a binary MDS *array* code beat every scalar-field-linear scheme. No $[4,2]$ MDS code exists over $\mathbb F_2$ itself.
4. **[proved]** *The disguise.* Let $V_n$ and $U_n$ be $\mathbb F_2$-planes in $\mathbb F_4^2$. Their redundancy $S$ is $8$ minus the rank of the eight functionals they induce on one file. Then:
   - The maximum of $\mathbb E[S_U]$, subject to $S_V=0$ and equal $GL_2(\mathbb F_4)$-orbit marginals on all six server pairs, is $3$. *Referee correction (2026-12-06):* this optimum is the value of a floating-point HiGHS solve, with no exact rational dual certificate. It is numerical evidence, not a proof. The `[proved]` tag covers only the facts about the attained templates below, which were checked exactly. The main result does not depend on this LP.
   - It is attained by one deterministic pair of templates $(V,U)$, listed in Details. Every pair $(V_i,V_j)$ is in the same $GL_2(\mathbb F_4)$-orbit as $(U_i,U_j)$, yet $S_V=0$ and $S_U=3$.
   - Over a prime field the only pair invariant is $\dim(V_i\cap V_j)$, and Sun–Jafar's Lemma 1 caps the overlap at $\alpha\le 1/3$. Here the effective overlap is $\alpha=1/2$, which is the $8/13$ value of Claim 1 of the coset-rigidity attempt.
5. **[proved, Lean]** The finite certificates in `lean/InfoTheory/PaperProofs/MdsPirSubfieldScheme.lean` are listed in Verification.
6. **[conjectural]** Subfield-linear schemes beat the $\mathbb F_q$-linear capacity $\frac{N^2-N}{N^2+2N-4}$ of Sun–Tao–Xu–Zhang for $(M,N,T,K)=(2,N,2,2)$ with $N\ge5$. Possibly they reach the general Shannon bound. The recursive Sun–Jafar bounds for $(4,2,2,M)$, $M\ge3$, may likewise be tight. Untested.

## Details

**Notation.** An $\mathbb F_2$-functional on a share $x\in\mathbb F_4^2$ is $x\mapsto\mathrm{Tr}(w\cdot x)$ with a unique $w\in\mathbb F_4^2$, where $\mathrm{Tr}\,z=z+z^2$. Then
$$\mathrm{Tr}(w\cdot(a+\omega b))=\mathrm{Tr}(w\cdot a)+\mathrm{Tr}(\omega w\cdot b),$$
so server 4's functional $w$ is the file functional $(w,\omega w)$ (`lift_correct`). Servers 1–3 give $(w,0)$, $(0,w)$ and $(w,w)$. A server query is an $\mathbb F_2$-subspace $R_n$ of pairs $(w,w')$, acting as $\mathrm{Tr}(w\cdot\text{share}_1)+\mathrm{Tr}(w'\cdot\text{share}_2)$. The server returns the values of the reduced-echelon basis of $R_n$.

**Templates (demand 1).** Query planes:

| server | $V_n$ (desired file) | $U_n$ (interference) |
|---|---|---|
| 1 | $\langle(1,0),(0,1)\rangle$ | $\langle(1,0),(0,1)\rangle$ |
| 2 | $\langle(1,0),(0,\omega)\rangle$ | $\langle(1,0),(0,\omega)\rangle$ |
| 3 | $\langle(1,1),(1,\omega)\rangle$ | $\langle(1,0),(\omega,\omega^2)\rangle$ |
| 4 | $\langle(\omega,0),(1,1)\rangle$ | $\langle(0,1),(\omega,\omega)\rangle$ |

Download spaces:
- Server 4 downloads all of $V_4\oplus U_4$, i.e. 4 bits.
- Servers $n\in\{1,2,3\}$ download the 3-dimensional space $\{(v,u)\in V_n\oplus U_n:\lambda(v)=\mu(u)\}$, where $\ker\lambda=\langle\ell_n\rangle$ and $\ker\mu=\langle m_n\rangle$.
- So a server downloads the pure symbols along $\ell_n$ and $m_n$, plus one mixed symbol.

The six flag choices $t=0,\dots,5$, used with probability $1/6$ each:

| $t$ | $(\ell_1,\ell_2,\ell_3)$ | $(m_1,m_2,m_3)$ |
|---|---|---|
| 0 | $(1,0),(1,0),(0,\omega^2)$ | $(0,1),(1,\omega),(1,0)$ |
| 1 | $(1,0),(0,\omega),(1,1)$ | $(0,1),(1,\omega),(\omega^2,\omega^2)$ |
| 2 | $(0,1),(1,\omega),(1,\omega)$ | $(1,0),(0,\omega),(\omega,\omega^2)$ |
| 3 | $(0,1),(1,\omega),(1,1)$ | $(1,0),(1,0),(\omega^2,\omega^2)$ |
| 4 | $(1,1),(1,0),(0,\omega^2)$ | $(1,1),(1,0),(1,0)$ |
| 5 | $(1,1),(0,\omega),(1,\omega)$ | $(1,1),(0,\omega),(\omega,\omega^2)$ |

These are the `FLAGS` and `template` data in the code and in the Lean file. The search script finds another, equivalent vertex of the same LP.

**Scheme.**
- The seed is $(t,g,h)$, uniform over $6\times GL_2(\mathbb F_4)^2$, which is $6\cdot180^2=194\,400$ seeds.
- Demand 1: server $n$ receives $R^t_n$ with $g$ applied on the right to the file-1 part and $h$ to the file-2 part, written $\Phi_{g,h}R^t_n$.
- Demand 2: the same query with the two file parts exchanged.

**Correctness (Claim 1).**
1. $\mathrm{GL}_2(\mathbb F_4)$ commutes with $\tau=\omega\cdot$ (`gl_commutes_tau`). Hence lifting commutes with the randomisation: $\mathrm{lift}_n(wg)=\mathrm{lift}_n(w)\,(g\oplus g)$ (`lift_equivariant`).
2. The lifted downloads of seed $(t,g,h)$ are therefore the image of those of template $t$ under an invertible map. That map preserves the subspace of file-1 functionals.
3. For each template, explicit $\mathbb F_2$-combinations of its 13 downloads equal the 8 coordinate functionals of file 1 (`decoders_ok`).
4. Answers are values of these functionals, and the pairing is additive (`pairing_add_left`) and nondegenerate (`pairing_nondeg`). So the same combinations of answer bits return the 8 trace coordinates of file 1, which determine it.
5. Demand 2 follows by the symmetry that exchanges the two files.

**Privacy (Claim 1).** Fix a pair $\{i,j\}$. `privacy_certs` supplies a permutation $\pi$ of templates and $g^*,h^*\in GL_2(\mathbb F_4)$ with
$$\mathrm{swap}(R^t_n)=\Phi_{g^*,h^*}R^{\pi t}_n\qquad (n\in\{i,j\},\ t=0..5).$$
1. Since $\mathrm{swap}\circ\Phi_{g,h}=\Phi_{h,g}\circ\mathrm{swap}$ and the action is on the right, the demand-2 view of seed $(t,g,h)$ equals the demand-1 view of seed $(\pi t,\,g^*h,\,h^*g)$.
2. The map $(t,g,h)\mapsto(\pi t,g^*h,h^*g)$ is a bijection of the seed set.
3. So every pair view has the same seed count under both demands. Singletons follow.

The certificate group elements are:
- pair $\{1,2\}$: $g^*=h^*=I$;
- pair $\{3,4\}$: $g^*=h^*=\begin{pmatrix}0&\omega^2\\ \omega&0\end{pmatrix}$;
- the other pairs: non-scalar $\mathbb F_4$-matrices.

These twists are what makes the non-adjacent pairs $\{1,3\}$ and $\{2,4\}$ private. Sun–Jafar's prime-field $8/13$ scheme for *cyclically adjacent* collusion (their §7.5.1) fails exactly there.

**Rate.** $8$ file bits for $3+3+3+4=13$ downloaded bits. The interference occupies $13-8=5$ dimensions: $8$ queried symbols carry $S_U=3$ redundancies.

**Search (Claim 4).** The search script runs two steps:
- *Step 1 (LP1).* Classify all $35^4$ plane 4-tuples by $S$ and by their six pair orbits, giving 15 ordered pair orbits and 7166 classes. Then solve the marginal-matching LP. Optimum: $\mathbb E[S_U]=3$, with one class each side, and each class is a single free orbit of size 180.
- *Step 2.* Enumerate the $4\cdot 3^6$ flag choices with server 4 full. Of these, 378 have full rank 13. The privacy LP over them is feasible. A vertex with 6-point support is the uniform mixture, which is checked exactly in rational arithmetic.

## Verification

- `code/verify_f2_over_f4_scheme.py` (≈40 s) builds the scheme in genuine $\mathbb F_4$ arithmetic.
  - It checks decodability for every one of the 194 400 seeds and both demands, by rank tests on the exact linear answer map.
  - It brute-forces all $2^{16}$ databases for the six base templates.
  - It compares seed counts of all pair views and single views under both demands.
  - Output: 0 correctness failures, and all 6 pairs and 4 singles equal.
- `code/verify_f2_over_f4_scheme_independent.py` (≈3 min) is an independent re-implementation. It uses log tables for $\mathbb F_4$ and RREF-matrix query encoding.
  - It solves an explicit decoder matrix for every seed and demand.
  - It applies that decoder to the unit databases and to 3 random databases per seed, with direct $\mathbb F_4$ storage.
  - It compares view counts.
  - Output: 0 failures, and all pair and single views equal.
- `code/f2_over_f4_scheme_search.py` (≈10 s, numpy and scipy/HiGHS) reproduces the search of Claim 4.
- Lean module `lean/InfoTheory/PaperProofs/MdsPirSubfieldScheme.lean`:
  - The `decide +kernel` proofs are kernel-evaluated. No `native_decide` is used.
  - Theorems: `pairing_add_left`, `pairing_nondeg`, `lift_correct`, `glF4_length`, `gl_commutes_tau`, `lift_equivariant`, `decoders_ok`, `privacy_certs`.
  - `lake build InfoTheory.PaperProofs.MdsPirSubfieldScheme` succeeds.
  - `lake env leanchecker InfoTheory.PaperProofs.MdsPirSubfieldScheme` exits 0.
  - The trailing `run_cmd` guard confirms that only `propext`, `Classical.choice` and `Quot.sound` are used.
- **Independent referee (2026-12-06, claude-opus-5-5).** See [2026-12-06-claude-opus-5-5-referee-8-13.md](2026-12-06-claude-opus-5-5-referee-8-13.md).
  - A new checker, `code/referee_8_13_independent.py`, was written from this file's tables and prose only. It shares no code with the files above. It confirms Claim 1 exhaustively over all 194 400 seeds and both demands: 0 decoding failures, all 6 pair and 4 single views equal, and 13 answer bits, so the rate is $8/13$.
  - The checker's sensitivity was confirmed: triples fail privacy, and template $t=0$ alone fails privacy.
  - The Lean `template` data equal the tables.
  - Model fit was confirmed against the frozen `HasMDSTPIRRate`, the Note's model, and Sun–Jafar §2, with $p=2$, $L=8$ and binary array MDS storage.
  - Sun–Jafar Theorem 4 (eq. (224)) applies as stated.
  - Neither Sun–Jafar Theorem 2 nor STXZ Theorem VI.5 covers $\mathbb F_2$-queries on $\mathbb F_4$ data. The $\mathbb F_4$ $3/5$ cap rests on the unrefereed STXZ v1.
  - Corrections made in place: Claim 4's LP optimum is relabelled as floating-point, and the significance row now reflects that Sun–Jafar Theorem 3 and §7.1.2 already settle points with $N<K+T$.
  - Status moved to `community-reviewed`.
- **Not yet formalized.** The Lean file certifies the finite core. The glue from Correctness and Privacy above, which turns these certificates into a term of the frozen `HasMDSTPIRRate` with a `Field` instance on $\mathbb F_4$, is written out by hand here and is not in Lean. The same holds for the resulting lower bound on `mdsTPirCapacity 4 2 2 2`. That is the next formal step.
- **Primary sources read.**
  - Sun–Jafar, arXiv:1701.07807v2 (accepted version of IEEE T-IT 64(2), 2018): §2 model, Theorem 2 and its proof, Theorem 4 and eq. (224), §7.5.
  - Sun–Tao–Xu–Zhang, arXiv:2603.10769v1: Example II.1, §VI.A, Lemmas VI.1–VI.2 and Theorem VI.5. Its "linear" means inner products over $\mathbb F_q$, the storage field.
  - Sun–Zhang, arXiv:2610.37412v1: Definition II.1 ("linear" means inner products, full support-rank).
- **Novelty check.**
  - Web search "MDS-TPIR capacity 8/13 (4,2,2,2) colluding servers achievable scheme" in extended mode, plus the three papers above. All of them describe the unrestricted capacity as open or settle only linear (full support-rank) classes.
  - Holzbaur et al. (IEEE T-IT 2022) restrict to linear, full support-rank schemes. Our scheme exceeds their bound of $4/7$, so it is not full support-rank, consistent with their remark that dropping full support-rank helps.
  - I found no scheme for $(4,2,2,2)$ above $3/5$ and no subfield-linear MDS-TPIR construction. Xu–Wang's binary subfield-subcode TPIR schemes concern replicated storage.

## Dead ends

1. *Single template with $\mathbb F_4$-linear randomisation, no mixture* (Step 2 deterministic). None of the 2916 flag choices is both decodable and private on its own: 0 hits. Privacy needs the mixture of six flag choices. The plane templates themselves can be deterministic.
2. *The coset-rigidity attempt's worry* that commuting with $\Omega$ forces $\mathbb F_4$-linearity. This is not an obstruction. Group invariance is imposed on the *distribution*, while the individual query spaces remain non-$\mathbb F_4$-invariant $\mathbb F_2$-planes. The obstruction in Dead end 3 of that attempt is therefore resolved.

## Full-Paper assessment (Note `paper/mds-tpir-asymptotic-capacity/` + today's result)

The paper itself is not edited. Scores use the *IEEE T-IT* axes of `paper/MANUSCRIPT_STANDARDS.md`.

| Axis | Score | Reason |
|---|---|---|
| Novelty | 5 | It settles a capacity explicitly left open in a T-IT paper (Sun–Jafar 2018, §7.5). It also shows that the published "linear capacity" ($3/5$) is an artifact of linearity over the storage field. |
| Significance | 4–5 | *Referee correction:* this is not the first exact finite-$M$ MDS-TPIR capacity with $K,T\ge2$. Sun–Jafar Theorem 3 and their §7.1.2 settle $(N,K,T,M)=(4,3,2,2)$ at $6/11$ and $(4,2,3,2)$ at $4/7$, both with $N<K+T$. To our knowledge, it is the first such capacity in the regime $N\ge K+T$, where all $T$-sets collude. Restricting to field-linear schemes loses rate, and that bears on every "linear capacity" converse in the area. The asymptotic Note supplies the $M\to\infty$ endpoint. |
| Correctness | 5 for the computations; formal glue pending | — |
| Exposition | — | Would need to be written. |

A combined Full Paper is plausible, titled along the lines of "MDS-TPIR: asymptotic capacity and an exact finite-file capacity via subfield-linear schemes". Two items gate it:
1. The Lean gate. The scheme theorem needs a full `HasMDSTPIRRate` instance, or a stated finite computation, labelled as numerically proved. The exhaustive exact verification above qualifies as the latter under §1.6.
2. A principled description of the construction, not just a searched table.

**Strongest case for rejection.** It is a single parameter point found by computer search, with no general family. The asymptotic and finite-$M$ parts share a setting but no technique. Generalizing the twisted-pair disguise to $(2,N,2,2)$ for $N\ge 5$, or to $M\ge3$ (Claim 6), would remove this objection and lift the paper clearly into Full-Paper territory.

## What remains open

- Any formal (Lean) assembly of Claim 1 into the frozen `HasMDSTPIRRate`.
- Capacity for $(4,2,2,M)$ with $M\ge3$.
- Capacity for $(2,N,2,2)$ with $N\ge5$, beyond field-linear schemes.
- A conceptual (non-search) family of subfield-linear schemes.
- The general finite-$M$ formula. The asymptotic Statement is already settled in this repository.

## References

- Prior attempts:
  - [2026-12-06-claude-opus-5-5-coset-rigidity.md](2026-12-06-claude-opus-5-5-coset-rigidity.md): Claims 1–3 and 6, Dead end 3.
  - [2026-11-30-gemini-4-neon-shannon-converse-and-schemes.md](2026-11-30-gemini-4-neon-shannon-converse-and-schemes.md): Shannon LP, $8/13$.
  - [2026-12-03-codex-attack-pir.md](2026-12-03-codex-attack-pir.md), [2026-12-05-sol-lit-audit.md](2026-12-05-sol-lit-audit.md).
- H. Sun and S. A. Jafar, "Private information retrieval from MDS coded data with colluding servers: Settling a conjecture by Freij-Hollanti et al.," *IEEE Trans. Inf. Theory* 64(2):1000–1022, 2018; [arXiv:1701.07807v2](https://arxiv.org/abs/1701.07807).
- R. Sun, R. Tao, J. Xu and Y. Zhang, "A disguise-and-squeeze PIR scheme for the MDS-TPIR setting and beyond," [arXiv:2603.10769v1](https://arxiv.org/abs/2603.10769), 2026.
- R. Sun and Y. Zhang, [arXiv:2610.37412v1](https://arxiv.org/abs/2610.37412), 2026.
- L. Holzbaur, R. Freij-Hollanti, J. Li and C. Hollanti, *IEEE Trans. Inf. Theory* 68(1):517–537, 2022.
- Code:
  - `code/f2_over_f4_scheme_search.py`
  - `code/verify_f2_over_f4_scheme.py`
  - `code/verify_f2_over_f4_scheme_independent.py`
- Lean: `lean/InfoTheory/PaperProofs/MdsPirSubfieldScheme.lean`.
