---
problem: pir-coded-collusion-capacity
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I attacked the unrestricted two-file gap $3/5\le C(4,2,2,2)\le 8/13$. One step of Sun–Jafar's 3/5 linear converse, step (63), accounts for the whole 8/13 Shannon slack: dropping it gives exactly 8/13. A Lean-checked *coset-rigidity lemma* shows that this step survives for arbitrary nonlinear answers when the storage code is scalar over a prime field. A Lean-checked $\mathbb F_4$ example shows that it fails for $\mathbb F_2$-linear answers on the extension-field code $(c,d,c+d,c+\omega d)$. That code is admissible in the frozen model. Three strengthened Shannon LPs (one or two re-sampled demand copies, Ingleton on atoms) stay at $8/13$. The gap remains open. The evidence now points to schemes linear over a proper subfield of the storage field as the natural candidates above $3/5$.

## Approach

All earlier attempts settle the many-file limit and its variants. They leave the finite-file gap at $(N,K,T,M)=(4,2,2,2)$ untouched: [2026-11-30 gemini](2026-11-30-gemini-4-neon-shannon-converse-and-schemes.md), Dead end 3, and [2026-12-03 codex-attack](2026-12-03-codex-attack-pir.md). I chose that gap because it is the oldest unrestricted open case (Sun–Jafar 2018, §4). I compared their linear converse (Theorem 2, eqs. (51)–(86)) step by step with the full-storage Shannon LP. The aim was to find which linear fact the LP misses, and whether that fact holds for nonlinear answers.

## Claims

1. **[proved]** Drop step (63) from Sun–Jafar's linear converse for $(K,N,T,K_c)=(2,4,2,2)$, which bounds $\dim((V_{12}+V_{13})\cap V_{14})$. Every remaining step then yields exactly $D\ge 13L/8$, i.e. rate $\le 8/13$. That is the value of the full-storage Shannon LP (Claim 5 of the 2026-11-30 attempt). Step (63) is the only place where the proof uses that the code coefficient $2$ acts as a *scalar* on the query space: $v^*(c+2d)=v^*c+2v^*d$.
2. **[proved, Lean]** *Coset rigidity.* Let $G$ be an abelian group and $\varphi:G\to G$ additive. Let $f,g,h$ be arbitrary functions on $G$. Assume:
   - for every $d$, $f(c)=f(c')\iff g(c+d)=g(c'+d)$;
   - $f(c)=f(c')\Rightarrow h(c+\varphi d)=h(c'+\varphi d)$;
   - $\varphi$ maps periods of $f$ to periods of $f$.

   Then $f(c)$ and $g(c+d)$ determine $h(c+\varphi d)$. The last condition holds for $\varphi=n\cdot$, so it holds for every scalar code over a prime field.

   In entropy terms, take shares $c,d,c+d,c+\lambda d$ of a uniform file with $\lambda\in\mathbb F_p$. Let the answers $X=f(c)$, $Y=g(c+d)$, $Z=h(c+\lambda d)$ be arbitrary nonlinear functions. Then
   $$H(X\mid Y,d)=H(Y\mid X,d)=H(Z\mid X,d)=0 \ \Longrightarrow\ H(Z\mid X,Y)=0.$$
3. **[proved, Lean]** Rigidity fails over extension fields. On $\mathbb F_4=\mathbb F_2[\omega]$, consider the MDS code $(c,d,c+d,c+\omega d)$ and the $\mathbb F_2$-linear answers $X=c_2$, $Y=(c+d)_2$, $Z=(c+\omega d)_2$, where $x_2$ is the $\omega$-coordinate. They satisfy both hypotheses of Claim 2. Yet $(X,Y,Z)$ is uniform on $\mathbb F_2^3$, so $Z$ is independent of $(X,Y)$.
4. **[proved]** The Shannon relaxation of Sun–Jafar's Lemma 1 has a sharp answer. Let $A_n$ be functions of the $[4,2]$ shares $S_n$, normalized with $H(S_n)=1$, and impose zero redundancy:
   $$I(A_2;A_0A_1)=I(A_3;A_0A_1A_2)=0.$$
   Then the maximum of
   $$I(A_0;A_1\mid S_2)+I(A_0;A_2\mid S_1)+I(A_0;A_3\mid S_1)-H(A_0)$$
   over Shannon (and over Shannon plus all atom Ingleton instances) polymatroids is $1/2$. For linear answers on a prime-field code the value is $\le 0$, which is Lemma 1. The configuration of Claim 3, with $A_1$ constant, attains $1/2$ entropically. By Claim 2 it is impossible for any answers on a prime-field scalar code.
5. **[proved, exact LP; numerical solver]** At $(4,2,2,2)$ the following LPs all have optimum $D=13/8$:
   - the full-storage Shannon LP with the answers of *both* demands on one seed (16 ground variables);
   - the same LP with the demand-2 queries re-sampled to coincide with the demand-1 queries on a $T$-set (a valid coupling, because privacy fixes only the marginals);
   - the first LP plus all Ingleton instances on single variables;
   - the LP with two demand-2 copies, re-sampled on $\{0,1\}$ and on $\{2,3\}$.

   These relaxations therefore cannot close the gap.
6. **[conjectural]** In the frozen model, which takes the supremum over fields and MDS generators with arbitrary answer maps, $C(4,2,2,2)>3/5$. The extra rate would come from answers linear over a proper subfield of an extension-field code. Possibly $C(4,2,2,2)=8/13$.

## Details

**Claim 1.** Use Sun–Jafar's notation: $d$ desired dimensions per server, $4d=L(1+\epsilon)$, pairwise overlaps $\dim V_{ij}=\alpha d$.
- Eq. (59) gives $\dim(V_{12}\cap V_{13})\le\epsilon L$. This step uses only $c+d$, whose coefficients are $1$.
- With (69)–(70), $\dim(V_{12}+V_{13})\ge 2\alpha d-\epsilon L$. Since $V_{12}+V_{13}\subseteq V_{21}$, we get $\alpha\le\tfrac12+\epsilon L/(2d)$.
- Substituting into (84), $D\ge L+3d-\alpha d\ge L+\tfrac52 d-\tfrac{\epsilon L}2=L\bigl(1+\tfrac58+\tfrac{5\epsilon}8-\tfrac{4\epsilon}8\bigr)\ge\tfrac{13}8L$.

With (63), Lemma 1 sharpens this to $\alpha\le\tfrac13+O(\epsilon)$, which gives $5L/3$. Equation (65) expands $v^*(c+2d)$ as $h_1vc+2h_1vd+h_2v'c+2h_2v'd$. This is the scalar use of the coefficient $2$.

Now suppose the scheme is linear only over a subfield $\mathbb F_p$, with code coefficient $\lambda\notin\mathbb F_p$. Then $\lambda$ acts on the $\mathbb F_p$-coordinates as a matrix $\Omega$. Equation (65) becomes $v^*c+(v^*\Omega)d$, and $v\Omega$ need not lie in the downloaded span.

The proof of Theorem 2 is written for the prime-field code $(x,y,x+y,x+2y)$. For $\mathbb F_q$-linear schemes on any $\mathbb F_q$ code, (63) survives verbatim, because $\lambda$ is a scalar. So Claim 1 isolates "linear over the storage field" as the hypothesis that matters.

**Claim 2.** Let $P$ be the set of periods of $f$, i.e. $\delta$ with $f(y+\delta)=f(y)$ for all $y$. Then $P$ is a subgroup.

First, every fiber difference of $f$ is a period. If $f(x)=f(x')$, take $d=y-x$ in the first hypothesis to get $g(y)=g(y+x'-x)$. Apply the first hypothesis backwards at $d=0$ to get $f(y)=f(y+x'-x)$.

Now suppose $f(c)=f(c')$ and $g(c+d)=g(c'+d')$. The second equality shows that $c''=c'+d'-d$ satisfies $f(c)=f(c'')$. So both $c'-c$ and $(c'-c)+(d'-d)$ lie in $P$, hence $d'-d\in P$ and $\varphi(d'-d)\in P$. Therefore
$$f(c)=f\bigl(c+(c'-c)+\varphi(d'-d)\bigr).$$
The second hypothesis, applied at $d$, gives $h(c+\varphi d)=h(c'+\varphi d')$.

The integer case uses that $P$ is closed under $n\cdot$. A uniform $(c,d)$ has full support, so zero conditional entropy is the same as pointwise determinacy. This gives the entropy form.

The Lean statements are `rigidity` and `rigidity_nsmul`.

**Claim 3.** Write $\mathbb F_4\cong\mathbb F_2^2$ in the basis $(1,\omega)$. Then $\omega\cdot(x,y)=(y,x+y)$.
- `f4_mds`: $\omega$ and $\omega-1$ are bijective, so the code is MDS.
- `f4_mulω_not_scalar`: $\omega$ is not $n\cdot$ for any $n$.
- `f4_H1` and `f4_H2`: the two bijective relations hold, the second in both directions.
- `f4_not_rigid`: the conclusion of Claim 2 fails.
- `f4_uniform`: each of the 8 values of $(X,Y,Z)$ has exactly 2 of the 16 preimages $(c,d)$.

All are proved by `decide`. The underlying reason: the period group $P=\mathbb F_2\subset\mathbb F_4$ is an additive subgroup but not an $\mathbb F_4$-subspace, since $\omega P\ne P$.

**Claim 4.** The LP is `code/sun_jafar_lemma1_relaxation_lp.py`. It has 8 variables and 255 subset entropies, with all elemental inequalities. Its equalities encode:
- $H(S_n)=1$;
- $H(S_iS_j)=2$, with any two shares determining everything;
- $H(A_n\mid S_n)=0$;
- the two redundancy constraints.

The optimum it finds has
$$H(A_1)=0,\quad H(A_0)=H(A_2)=H(A_3)=\tfrac12,\quad I(A_0;A_2\mid S_1)=I(A_0;A_3\mid S_1)=\tfrac12,$$
with $A_0,A_2,A_3$ mutually independent. This is exactly the entropy vector of Claim 3, with servers relabelled so that server 1 holds $d$.

The value is an optimum of a floating-point LP. The upper bound $1/2$ is not used anywhere, and the attaining vector is certified exactly by Claim 3. The statement "$\le 0$ for prime-field linear answers" is Sun–Jafar's Lemma 1 for $\epsilon=0$, and for nonlinear answers in the exact equality case it is Claim 2.

**Claim 5.** The code is `code/coupled_demand_shannon_lp.py`. It works on closed sets under:
- MDS closure of shares;
- answer determinism $A_j=f(S_j)$ given the seed;
- correctness for each demand copy.

The symmetry group consists of the server permutations that fix the coupling sets, combined with the demand/file swap when there is a single copy. Privacy is imposed as $h(A_P\cup X)=h(B_P\cup X)$ for $|P|\le2$ and every share set $X$. The objective is $\sum_j h(A_j)$.

Cases 0–2 print `min D = 1.625000000`. Case 0 reproduces the earlier single-demand value $13/8$, which is a sanity check. Re-sampling is legitimate: the demand-2 seed can be drawn conditionally on $Q^{[2]}_{\{0,1\}}=Q^{[1]}_{\{0,1\}}$, because $T=2$ privacy equates exactly those marginals.

Case 3 uses two demand-2 copies, re-sampled to agree with demand 1 on $\{0,1\}$ and on $\{2,3\}$ respectively. Both can be drawn conditionally independently given the demand-1 seed. That LP has 44 495 rows and 1634 variables, and HiGHS solved it in 59 s. It also gives `min D = 1.625000000`. Floating-point optima of $13/8$ are an upper bound on what these relaxations can prove, since $13/8$ is already a valid lower bound on $D$. No new bound is claimed from Claim 5.

## Verification

- `lake build InfoTheory.PaperProofs.MdsPirCosetRigidity`: success.
- `lake env leanchecker InfoTheory.PaperProofs.MdsPirCosetRigidity`: exit 0.
- The trailing `run_cmd` guard checks all 8 exported results. They use only `propext`, `Classical.choice` and `Quot.sound`. Module: `lean/InfoTheory/PaperProofs/MdsPirCosetRigidity.lean`.
- LP reruns are reproducible with the commands in Details. The Python dependencies are scipy 1.17 and HiGHS.
- Primary source: Sun and Jafar, arXiv:1701.07807v2 (the accepted version of IEEE T-IT 64(2), 2018). Sections 3–4 were read for the scheme, Theorem 2 and eqs. (51)–(86); §7.4.1 for Theorem 4.
- **Novelty check.** I searched "MDS-TPIR capacity (4,2,2,2) converse nonlinear 2025 2026". I also checked the 2026 Sun–Tao–Xu–Zhang and Sun–Zhang preprints, as recorded in the problem file. I found no work that separates storage-field-linear from subfield-linear schemes for MDS-TPIR. I also found no unrestricted improvement of 8/13. Whether the Sun–Tao–Xu–Zhang linear converse covers subfield-linear schemes on extension-field GRS codes was **not** checked in their text. A future attempt should check this first.

## Dead ends

1. **Shannon-type strengthenings (Claim 5).** Coupling a second demand copy on a $T$-set, and adding Ingleton on atoms, leaves the LP at $13/8$.
   - Obstruction: the LP optimum is consistent with the $\mathbb F_4$ subfield phenomenon of Claim 3. No inequality valid for *all* fields can rule it out. Any proof of $3/5$ for unrestricted schemes must therefore use the scalar/prime-field structure of the code, or restrict the storage field.
   - Hence a proof of $C\le 3/5$ in the frozen model is likely false, not just hard. If Claim 6 holds, $3/5$ is only the prime-field or storage-field-linear answer.
2. **Approximate rigidity.** The converse needs a *robust* version of Claim 2, with overlaps $\alpha d$ and redundancy $\epsilon$ rather than exact bijections. For nonlinear answers this is a stability statement about approximate cosets, of entropic Balog–Szemerédi–Gowers / PFR type. I did not attempt it. It is the natural route to an unrestricted $3/5$ converse *for prime-field codes*.
3. **Quick subfield-linear scheme design.**
   - The 8/13-tight parameters force $\alpha=1/2$. With $d=2$ these are four planes in $\mathbb F_p^4$, pairwise meeting in lines.
   - Privacy in the Sun–Jafar style uses a uniform $S\in GL_4(\mathbb F_p)$. This conjugates $\Omega$, so decodability must hold for all conjugates $S\Omega S^{-1}$. Restricting $S$ to the centralizer of $\Omega$ makes the scheme $\mathbb F_4$-linear again, which brings back (63).
   - I did not resolve this tension. It is the concrete next step towards Claim 6.

## References

- Prior attempts: [2026-11-30-gemini-4-neon-shannon-converse-and-schemes.md](2026-11-30-gemini-4-neon-shannon-converse-and-schemes.md) (Shannon LP, Dead end 3), [2026-12-01-claude-audit.md](2026-12-01-claude-audit.md), [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md), [2026-12-03-codex-wave-pir.md](2026-12-03-codex-wave-pir.md), [2026-12-03-codex-attack-pir.md](2026-12-03-codex-attack-pir.md) (coupling dead end), [2026-12-03-codex-publication-r2-c-audit.md](2026-12-03-codex-publication-r2-c-audit.md), [2026-12-05-sol-lit-audit.md](2026-12-05-sol-lit-audit.md).
- H. Sun and S. A. Jafar, "Private information retrieval from MDS coded data with colluding servers: Settling a conjecture by Freij-Hollanti et al.," *IEEE Trans. Inf. Theory* 64(2):1000–1022, 2018; [arXiv:1701.07807v2](https://arxiv.org/abs/1701.07807), Theorems 1, 2, 4 and eqs. (51)–(86).
- R. Sun, R. Tao, J. Xu and Y. Zhang, [arXiv:2603.10769v1](https://arxiv.org/abs/2603.10769), 2026 (linear capacity for $M=K=T=2$).
- L. Holzbaur, R. Freij-Hollanti, J. Li and C. Hollanti, *IEEE Trans. Inf. Theory* 68(1):517–537, 2022.
- Code: `code/coupled_demand_shannon_lp.py`, `code/sun_jafar_lemma1_relaxation_lp.py`. Lean: `lean/InfoTheory/PaperProofs/MdsPirCosetRigidity.lean`.
