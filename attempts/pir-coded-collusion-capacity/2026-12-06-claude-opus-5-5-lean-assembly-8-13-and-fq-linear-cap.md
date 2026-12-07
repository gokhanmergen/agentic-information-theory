---
problem: pir-coded-collusion-capacity
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

1. **Lean assembly of the $8/13$ achievability.** The rate-$8/13$ scheme of [2026-12-06-claude-opus-5-5-subfield-scheme-8-13.md](2026-12-06-claude-opus-5-5-subfield-scheme-8-13.md) is now a kernel-checked term of the frozen predicate. `hasRate_8_13 : HasMDSTPIRRate F4 4 2 2 2 (8 / 13)` covers correctness for every database, seed and demand, and exact 2-privacy on every set of at most 2 servers. `capacity_ge_8_13 : 8/13 ≤ mdsTPirCapacity 4 2 2 2` follows. The upper bound $C(4,2,2,2)\le 8/13$ (Sun–Jafar Theorem 4) remains cited, not formalized.
2. **A self-contained proof of the storage-field-linear $3/5$ cap.** At $(4,2,2,2)$, every zero-error, 2-private scheme whose answers are $\mathbb F_q$-linear functions of shares of a scalar $[4,2]$ MDS code over $\mathbb F_q$ has rate $\le 3/5$. The proof takes one page and uses two linear-algebra facts. Both facts fail for $\mathbb F_2$-subspaces of $\mathbb F_4^L$, which is exactly how the $8/13$ scheme escapes the cap. So the separation claim no longer depends on the unrefereed Sun–Tao–Xu–Zhang preprint. This proof is not formalized.

## Approach

**Target 1.** The certificate module `MdsPirSubfieldScheme` checks Nat-encoded span equalities. The frozen model needs more:
- the query must be a *value* whose distribution on every server pair is demand-independent;
- the answer must lie in `Fin (D j)` with $\prod D_j=2^{13}$.

A span (subspace) has no canonical ordered basis that is easy to reason about. I therefore made the query an *ordered* basis and added one more piece of randomness: a uniform $\mathbb F_2$-basis change $A_n\in GL_{d_n}(\mathbb F_2)$ per server. The privacy certificate is then refined from span equality to an explicit change-of-basis matrix $M_{k,t,n}$ with
$$\mathrm{swap}\circ B^t_n = M_{k,t,n}\cdot\Phi_{g^*_k,h^*_k}(B^{\pi_k t}_n).$$
This turns privacy into an exact seed bijection. Correctness is proved through linearity, not enumeration. The randomisation $(g,h)$ moves from the functionals to the data ($\langle wg,x\rangle=\langle w,gx\rangle$), so every seed reduces to one of six template decodings. Each template decoding is a field-level identity between file functionals, checked by `decide`.

**Target 2.** I re-derived the linear converse directly in the language of lifted subspaces $X\otimes g_n\subseteq\mathbb F_q^L\otimes\mathbb F_q^2$. This isolates the two places where the scalar action of the code coefficients is used.

## Claims

1. **[proved, Lean]** `InfoTheory.PaperProofs.MdsPirSubfieldRate.hasRate_8_13 : HasMDSTPIRRate F4 4 2 2 2 (8 / 13)`. Here `F4` is a four-element field defined in the module, with a `Field` instance whose axioms are checked by `decide`.
   - The witness uses $L=2$ and $G$ with columns $(1,0),(0,1),(1,1),(1,\omega)$, proved MDS in `G_mds`.
   - Answer sizes are $D=(8,8,8,16)$.
   - Seeds are `Fin 6 × GL₂(F₄) × GL₂(F₄) × Π_n GL_{d_n}(F₂)`, with $d=(3,3,3,4)$. That is $6\cdot180^2\cdot168^3\cdot20160$ seeds, encoded via `Fintype.equivFin`.
   - The decoder is a choice function: it returns the demanded file of any database consistent with the answers. Correctness is the statement that the answers determine the demanded file.
2. **[proved, Lean]** `capacity_ge_8_13 : (8 / 13 : ℝ) ≤ mdsTPirCapacity 4 2 2 2`. Boundedness of the rate set is `Known.Certificates.PirCodedCollusionCapacity.rateSet_bddAbove`.
3. **[proved; cited]** $C(4,2,2,2)=8/13$ in the frozen model.
   - The lower bound is Claim 2.
   - The upper bound is Sun–Jafar Theorem 4 (eq. (224), arXiv:1701.07807v2). It is also reproduced by the in-repo exact Shannon LP, Claim 5 of [2026-11-30-gemini-4-neon](2026-11-30-gemini-4-neon-shannon-converse-and-schemes.md). It is **not** formalized in Lean. The formal converse in `Solutions/PirCodedCollusionCapacity.lean` gives only $C(4,2,2,2)\le 3/4$ at $M=2$.
4. **[proved]** *$\mathbb F_q$-linear cap.* Let $\mathbb F_q$ be any finite field and $g_1,\dots,g_4\in\mathbb F_q^2$ pairwise linearly independent. Store two files $W_1,W_2\in\mathbb F_q^{L\times2}$ with share $W_mg_n$ at server $n$. Consider any zero-error, 2-private scheme with fixed answer alphabets in the frozen model whose answers are $\mathbb F_q$-linear. That is, for each query $q$ to server $n$, the map from stored shares to answers is an injective function of an $\mathbb F_q$-linear map. Then its rate is at most $3/5$.
5. **[proved]** *Exactly where subfield-linear schemes escape.* The proof of Claim 4 uses $c\,X=X$ for code-derived scalars $c\in\mathbb F_q^*$ in exactly two places: the triple-sum identity (T) and the relation bound (R) below. For the $\mathbb F_2$-subspaces of the $8/13$ scheme, both the summed form of (R) and the resulting interference bound fail numerically:
   - $2P=10>5A-8L'=8$;
   - $\tfrac34A-\tfrac16P=5.17>\dim J=5$.
6. **[heuristic]** The same two-inequality method should reproduce the $\mathbb F_q$-linear capacity $\frac{N^2-N}{N^2+2N-4}$ of Sun–Tao–Xu–Zhang at $(2,N,2,2)$ by averaging over $N$ servers. I did not carry this out.

## Details

### Claim 1: the scheme as formalized

**Notation.**
- File $m$ is a matrix $W_m\in\mathbb F_4^{2\times2}$, indexed by (stripe $\ell$, message symbol $r$). Server $n$ stores $s_m=W_m\,\mathrm{col}_n$.
- A server functional is $f=(f_0,f_1)\in(\mathbb F_4^2)^2$. Its bit is
  $$\mathrm{sval}(f,s)=\mathrm{Tr}\Big(\sum_m f_m\cdot s_m\Big)\in\mathbb F_2.$$
- The randomisation is $\Phi_{g,h}(f)=(f_0g,\,f_1h)$.
- Swapping the files is $\mathrm{swap}(f)=(f_1,f_0)$.
- $(A\bullet B)_i=\sum_l A_{il}B_l$ applies an $\mathbb F_2$ basis change.

**Scheme.**
- Seed $(t,g,h,A)$. For demand 0, server $n$ receives the ordered list $A_n\bullet\Phi_{g,h}(B^t_n)$ of $d_n$ functionals. For demand 1 it receives $\mathrm{swap}$ of that list.
- The templates $B^t_n$ are the `template` data of `MdsPirSubfieldScheme`. `tplP_eq_template` proves equality with that list.
- The answer is the vector of $d_n$ bits, encoded by `finFunctionFinEquiv` into `Fin (2^{d_n})`.

**Correctness** (`tpl_decode`, `decode0`, `decode`, `dec_correct`).
1. Field-level decoder certificate `decoder_cert`: for each template $t$ and each of the 8 trace coordinates $W\mapsto\mathrm{Tr}(xW_{0,\ell r})$ with $x\in\{1,\omega\}$, a listed subset of the 13 downloads lifts to exactly that coordinate functional. The lift identity is `sval_stored`: $\mathrm{sval}(f,\mathrm{stored}_n W)=\mathrm{fval}(\mathrm{lift}_n f,W)$, proved for all $f$ and $W$ by ring algebra.
2. If all bits agree on $W$ and $W'$, then all 8 trace coordinates of file 0 agree. `trace_inj` then gives $W_0=W'_0$.
3. Basis change: the bits on $A_n\bullet\Phi B$ are $A_n$ times the bits on $\Phi B$. $A_n$ is invertible, so the bits on $\Phi B$ agree.
4. Group action: $\mathrm{sval}(\Phi_{g,h}f,s)=\mathrm{sval}(f,(gs_0,hs_1))$ by `dotProduct_mulVec`, and $g\,(W_m\mathrm{col}_n)=(gW_m)\mathrm{col}_n$. So step 2 applies to the database $(gW_0,hW_1)$, and $g$ is cancelled.
5. Demand 1 is demand 0 on the file-swapped database (`sval_swap`).

**Privacy** (`privacy_cert`, `M_ok`, `sigma_inj`, `raw_one_eq`, `privacy_one_zero`).
- For the pair index $k$, define
  $$\sigma_k(t,g,h,A)=\big(\pi_kt,\ g^*_kh,\ h^*_kg,\ A'\big),\qquad A'_n=A_nM_{k,t,n}\ \text{for } n\in\text{pair }k,\quad A'_n=A_n\ \text{otherwise}.$$
- $\sigma_k$ is injective, hence a bijection of the seed set.
- For $n$ in pair $k$, the demand-1 query of $u$ equals the demand-0 query of $\sigma_k u$:
  $$\mathrm{swap}(A\bullet\Phi_{g,h}B^t)=A\bullet\Phi_{h,g}(\mathrm{swap}B^t)=A\bullet\Phi_{h,g}(M\bullet\Phi_{g^*,h^*}B^{\pi t})=(AM)\bullet\Phi_{g^*h,\,h^*g}B^{\pi t}.$$
- `cover` shows that every set of at most 2 servers lies in some pair. Then `Finset.card_bij` gives equal filter cardinalities for every observation `qObs`.
- $\pi_k$, $g^*_k$ and $h^*_k$ are the `privCert` data of the certificate module (`privData_eq`). The 72 matrices $M_{k,t,n}$ and their inverses are new data, generated by an exact $\mathbb F_2$ solve.

**Rate.** $\sum_j\log_2 D_j=3+3+3+4=13$ and $LK\log_2|\mathbb F_4|=8$.

### Claim 4: proof of the $3/5$ cap

**Notation.** Write $E=\mathbb F_q^L\otimes\mathbb F_q^2$, which has dimension $2L$. A file is an element of $E$, and a server-$n$ functional $x\in\mathbb F_q^L$ on one file lifts to $x\otimes g_n\in E$.

**Setup for one seed.**
- Let $R_n\subseteq\mathbb F_q^L\oplus\mathbb F_q^L$ be the row space of server $n$'s linear answer map, with one component per file.
- Under demand 1, put $V_n=\pi_1R_n$ and $U_n=\pi_2R_n$.
- Let $\Lambda=\sum_n\{(v\otimes g_n,u\otimes g_n):(v,u)\in R_n\}$.

The answers take $q^{\dim R_n}$ distinct values, so $\log_q D_n\ge\dim R_n$ for every seed.

**(1) Correctness gives $\Lambda\supseteq E\oplus0$.** Suppose a file-1 functional $\xi\notin\Lambda$. Then some database in $\Lambda^\perp$ has $\xi\ne0$. It has the same answers as the zero database but a different file 1, so decoding fails. Hence
$$\sum_n\log_qD_n\ \ge\ \dim\Lambda\ =\ 2L+\dim J(U),\qquad J(U):=\sum_n U_n\otimes g_n .$$
Under demand 2, the same argument gives $\sum_nX_n\otimes g_n=E$ for $X_n:=\pi_2R'_n$.

**Notation for the statistics.** For subspaces $Y_n$ write $a_n=\dim Y_n$, $p_{ij}=\dim(Y_i\cap Y_j)$, $A=\sum a_n$ and $P=\sum_{i<j}p_{ij}$. The relation space is
$$\mathrm{Rel}(Y)=\Big\{(y_n)\in\textstyle\prod Y_n:\sum y_n\otimes g_n=0\Big\},$$
so $\dim\sum_nY_n\otimes g_n=A-\dim\mathrm{Rel}(Y)$.

**(T) Triple-sum identity.** For distinct $i,j,k$, write $g_k=\alpha g_i+\beta g_j$ with $\alpha\beta\ne0$. A relation on $\{i,j,k\}$ has $y_i=-\alpha y_k$ and $y_j=-\beta y_k$. Since $\alpha Y_i=Y_i$, this gives
$$\dim(Y_i\otimes g_i+Y_j\otimes g_j+Y_k\otimes g_k)=a_i+a_j+a_k-\dim(Y_i\cap Y_j\cap Y_k).$$
Bound the triple intersection by $\min(p_{ij},p_{ik},p_{jk})\le\frac13(p_{ij}+p_{ik}+p_{jk})$ and average over the 4 triples. Each pair lies in 2 triples, so
$$\dim J(U)\ \ge\ \tfrac34A(U)-\tfrac16P(U).$$

**(R) Relation bound.** Fix $n$, put $B_j=Y_n\cap Y_j$ for $j\ne n$, and choose a basis $(g_n,h)$ of $\mathbb F_q^2$ with $g_j=s_jg_n+t_jh$, $t_j\ne0$.
- Let $(y_j)_{j\ne n}\in\prod B_j$ satisfy $\sum t_jy_j=0$. Set $y_n=-\sum s_jy_j$, which lies in $Y_n$ because $B_j\subseteq Y_n$. This defines an element of $\mathrm{Rel}(Y)$, and the map is injective.
- Since $t_jB_j=B_j\subseteq Y_n$, the kernel of $(y_j)\mapsto\sum t_jy_j$ has dimension at least $\sum_jp_{nj}-a_n$.

Hence
$$\dim\mathrm{Rel}(Y)\ \ge\ \sum_{j\ne n}p_{nj}-a_n\qquad\text{for each }n.$$

**(2) Desired side, demand 2.** $\sum X_n\otimes g_n=E$ means $\dim\mathrm{Rel}(X)=A(X)-2L$, and in particular $A(X)\ge 2L$. Summing (R) over $n$:
$$2P(X)-A(X)\le4(A(X)-2L),\qquad\text{i.e.}\qquad 2P(X)\le5A(X)-8L.$$

**(3) Privacy.** $(U_i,U_j)$ under demand 1 and $(X_i,X_j)$ under demand 2 are the same function, $\pi_2$, of the pair of queries. So they have the same law, and
$$\bar A:=\mathbb E_1A(U)=\mathbb E_2A(X),\qquad \bar P:=\mathbb E_1P(U)=\mathbb E_2P(X).$$

**(4) Combine.**
$$\mathbb E_1\dim J(U)\ \ge\ \tfrac34\bar A-\tfrac16\bar P\ \ge\ \tfrac34\bar A-\tfrac{5\bar A-8L}{12}\ =\ \tfrac{\bar A+2L}{3}\ \ge\ \tfrac{4L}{3}.$$
Therefore $\sum_n\log_qD_n\ge2L+\frac{4L}3=\frac{10L}3$, and the rate $2L/\sum_n\log_qD_n$ is at most $3/5$. ∎

Remarks on the proof:
- Summed (R) with $A=2L$ is Sun–Jafar's Lemma 1, overlap $\le a/3$.
- [heuristic] Replace (R) by the weaker "any three of the $X_n$ span $\mathbb F_q^L$" constraint, and (T) by $\dim J\ge a_k+\dim(U_i+U_j)$. In the server-symmetric relaxation this gives only $\dim J\ge 5L/4$, i.e. the Shannon value $8/13$.
- No assumption on $q$ is used. The scalar MDS code may be any $[4,2]$ code over $\mathbb F_q$.

## Verification

- `lake build InfoTheory.PaperProofs.MdsPirSubfieldRate` succeeds; the module builds in about 35 s.
- `lake env leanchecker InfoTheory.PaperProofs.MdsPirSubfieldRate` exits 0.
- The trailing `run_cmd` guard checks 10 results and finds only `propext`, `Classical.choice` and `Quot.sound`.
- No `sorry` and no `native_decide`. Finite facts use `decide`, and `M_ok` uses `decide +kernel`.
- `Problems/`, `Known/`, `Bridge/` and existing modules are untouched. The module imports `MdsPirSubfieldScheme` and `Known.Certificates.PirCodedCollusionCapacity`.
- `code/fq_linear_three_fifths_check.py` (under 1 s, seeded) tests (T) and (R) on random $\mathbb F_q$-subspace 4-tuples:
  - $q=3,L=3$ (150); $q=3,L=4$ (60); $q=5,L=2$ (150); $q=7,L=2$ (100).
  - Result: 0 violations.
  - It also evaluates the $8/13$ scheme's $\mathbb F_2$-subspaces of $\mathbb F_4^2$, giving the failures listed in Claim 5.
  - This is a sanity check of the two lemmas, not a proof.
- Claim 4 has not been independently refereed.

## Dead ends

1. *Span (subspace) as the query value.* Spans make privacy immediate from `privacy_certs`. But the answer then needs an ordered basis chosen from the span. Proving properties of a canonical basis (greedy or RREF) over all $6\cdot180^2\cdot4=777\,600$ cases $(t,g,h,n)$ is out of reach for kernel `decide`, and a generic proof is long. A uniform per-server $GL_{d_n}(\mathbb F_2)$ basis change avoids canonical forms altogether. It costs only 72 extra certificate matrices.
2. *Formalizing the $8/13$ converse.* The Sun–Jafar Theorem 4 bound needs a several-step Shannon argument with two demands. The entropy toolkit in `Solutions/PirCodedCollusionCapacity.lean` is `private`, so it would have to be re-proved. I did not attempt this within the budget.
3. *Formalizing Claim 4.* This needs a definition of "$\mathbb F_q$-linear scheme" on top of the frozen model, plus `finrank` bookkeeping for (T) and (R). The mathematics is short, but the formal plumbing exceeded the remaining budget.

## What remains open

- Lean formalization of the upper bound $C(4,2,2,2)\le 8/13$, which would make $C(4,2,2,2)=8/13$ fully formal.
- Lean formalization of Claim 4, and a referee pass on it.
- The open questions of the earlier attempts remain: $(4,2,2,M)$ for $M\ge3$; $(2,N,2,2)$ for $N\ge5$ beyond field-linear schemes; a conceptual family.

## References

- Prior attempts:
  - [2026-12-06-claude-opus-5-5-subfield-scheme-8-13.md](2026-12-06-claude-opus-5-5-subfield-scheme-8-13.md): the scheme;
  - [2026-12-06-claude-opus-5-5-referee-8-13.md](2026-12-06-claude-opus-5-5-referee-8-13.md): the referee, who noted the reliance on STXZ v1;
  - [2026-12-06-claude-opus-5-5-subfield-structure-and-n5-obstructions.md](2026-12-06-claude-opus-5-5-subfield-structure-and-n5-obstructions.md);
  - [2026-12-06-claude-opus-5-5-coset-rigidity.md](2026-12-06-claude-opus-5-5-coset-rigidity.md): step (63);
  - [2026-11-30-gemini-4-neon-shannon-converse-and-schemes.md](2026-11-30-gemini-4-neon-shannon-converse-and-schemes.md).
- H. Sun and S. A. Jafar, *IEEE Trans. Inf. Theory* 64(2):1000–1022, 2018; [arXiv:1701.07807v2](https://arxiv.org/abs/1701.07807), Theorems 2 and 4. Not re-read in this attempt; cited as recorded in the prior attempts.
- R. Sun, R. Tao, J. Xu and Y. Zhang, [arXiv:2603.10769v1](https://arxiv.org/abs/2603.10769), Theorem VI.5. Claim 4 removes the dependence on it for $(4,2,2,2)$.
- Novelty: Claim 4's two-inequality proof is my own derivation. It recovers a known value ($3/5$) for a class already covered by Sun–Jafar (prime-field code) and STXZ (any $\mathbb F_q$ code). The only new content is the short self-contained form and the explicit identification of (T) and (R) as the scalar steps.
- Lean: `lean/InfoTheory/PaperProofs/MdsPirSubfieldRate.lean` (new) and `lean/InfoTheory/PaperProofs/MdsPirSubfieldScheme.lean`.
- Code: `code/fq_linear_three_fifths_check.py` (new).
