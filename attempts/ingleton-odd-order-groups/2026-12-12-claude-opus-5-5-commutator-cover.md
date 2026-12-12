---
problem: ingleton-odd-order-groups
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I prove a commutator-cover obstruction for Ingleton offenders in finite $p$-groups. In any
offender, no entry $G_i$ can have commutators that span $G'/\gamma_3(G)(G')^p$. One consequence
is that a *minimal* $p$-group violator $G$ (no proper subgroup contains an offender) has
$w(G)=\log_p|G':\gamma_3(G)(G')^p|\ge2$. This makes $d(G)\ge3$ and, with Paajanen's class bound,
gives

$$|G|\;\ge\;p^{\,d+w+c-2}\;\ge\;p^{\,p+3}.$$

Consequences:
- **Every finite $p$-group of order at most $p^{p+2}$ satisfies the group Ingleton inequality.**
  Paajanen's theorem covers only order at most $p^p$.
- For every $p$-group $M$ of order at most $p^{p+2}$ and every finite abelian group $A$, the
  group $M\times A$ satisfies the inequality. This is an unbounded-order family that contains
  groups of class $p$ and $p+1$.
- At order exactly $p^{p+3}$, any counterexample must have one rigid lower-central profile.

This strictly generalizes the two-generator exclusion of `2026-12-03-codex-scheduled.md`
(Claim 2). The odd-order question remains open.

## Approach

Craven's containment reduction (the proof of his Theorem 1.3) shows that an entry $G_i$
containing a nontrivial normal subgroup $N$ pushes the offender down to $G/N$. Taking $N=G'$
lands in an abelian group, which has no offenders. In a nilpotent group, the Frattini argument
upgrades "the commutators of $G_i$ cover $G'$ modulo $\gamma_3(G)(G')^p$" to "$G_i\supseteq G'$".
This turns into a statement about isotropic subspaces of an alternating form on
$V=G/\Phi(G)$. Craven's Proposition 5.3 says that offender images in $V$ pairwise span $V$.
Against an alternating form with one-dimensional values, these two facts are incompatible.

Notation. $G_S=\bigcap_{i\in S}G_i$. Ingleton ratio
$R=\frac{|G_{12}||G_{13}||G_{14}||G_{23}||G_{24}|}{|G_1||G_2||G_{34}||G_{123}||G_{124}|}$, so an
offender has $R>1$. This is the orientation of
`InfoTheory.Problems.IngletonOddOrderGroups.SatisfiesGroupIngleton`. For a finite $p$-group $H$:
- $d(H)=\log_p|H:\Phi(H)|$;
- $c(H)$ is the nilpotency class;
- $N(H)=\gamma_3(H)(H')^p$;
- $w(H)=\log_p|H':N(H)|$.

A **minimal violator** is a group containing an offender such that no proper subgroup contains
one. This is Craven's definition in §5.

## Claims

1. **[proved] (Containment lemma.)** Let $(G_1,\dots,G_4)$ be an offender in a finite group
   $G$, and let $1\ne N\lhd G$ with $N\le G_i$ for some $i$. Then $G/N$ contains an offender.
   In particular, if $G'\ne1$ then no $G_i$ contains $G'$.
2. **[proved] (Cover lemma.)** Let $G$ be a finite $p$-group and $K\le G$. If
   $[K,K]\,\gamma_3(G)\,(G')^p\supseteq G'$, then $K\supseteq G'$.
3. **[proved] (Commutator-cover obstruction.)** Let $G$ be a finite $p$-group. Put
   $V=G/\Phi(G)$ and $W=G'/N(G)$, both elementary abelian, and let $\beta:V\times V\to W$ be
   the commutator map. Then $\beta$ is a well-defined alternating bilinear map whose image spans
   $W$. For every offender $(G_1,\dots,G_4)$ in $G$ and every $i$, with $U_i$ the image of
   $G_i$ in $V$, the set $\beta(U_i,U_i)$ does **not** span $W$.
4. **[proved] (Minimal violators.)** If a finite $p$-group $G$ is a minimal violator, then:
   - $w(G)\ge2$;
   - $d(G)\ge3$;
   - $c(G)\ge p$;
   - $|G|\ge p^{d(G)+w(G)+c(G)-2}\ge p^{p+3}$.

   Equivalently: a finite $p$-group satisfies Ingleton if each of its subgroups $H$ with
   $c(H)\ge p$ has $w(H)\le1$.
5. **[proved] (Order and product corollaries.)**
   - (a) Every finite $p$-group of order at most $p^{p+2}$ satisfies the group Ingleton
     inequality.
   - (b) Every finite nilpotent group whose Sylow $p$-subgroup has order at most $p^{p+2}$, for
     each prime $p$, satisfies it.
   - (c) If $M$ is a finite $p$-group of order at most $p^{p+2}$ and $A$ is any finite abelian
     group, then $M\times A$ satisfies it.
6. **[proved] (The first open order.)** Let $|G|=p^{p+3}$ and suppose $G$ contains an
   offender. Then $G$ is a minimal violator, every proper quotient satisfies Ingleton, and:
   - $d(G)=3$, $w(G)=2$ and $c(G)=p$;
   - $G/G'\cong C_p^3$, so $\Phi(G)=G'$;
   - $G'/\gamma_3(G)\cong C_p^2$;
   - $|\gamma_j(G)/\gamma_{j+1}(G)|=p$ for $3\le j\le p$.

   By `2026-12-03-codex-scheduled.md` (Claim 3), every offender in such a $G$ has ratio
   exactly $p$. Its four images in $V\cong\mathbb F_p^3$ are planes, no three of which share a
   line. Moreover, at least two of the four planes $U_i$ satisfy the extra constraint
   $\dim\big(\beta(\Lambda^2U_i)+P(U_i)\big)\le1$ in $W$, where $P:V\to W$ is the $p$-power
   map.
7. **[proved] (Comparison.)** Claim 4 contains Claim 2 of `2026-12-03-codex-scheduled.md`: a
   two-generated group has $w\le\binom22=1$. It also contains the two-generated case of
   Claim 4 of `2026-12-03-codex-attack-ingleton-odd.md`.

## Details

### 1. Containment lemma

This is the containment form of Craven's proof of Theorem 1.3 (published version, §3). The
argument only *uses* the hypothesis $N\le H_i$ for some $i$. It replaces one entry at a time by
$NH_j$ and checks with his Lemmas 2.2–2.3 that the left side grows by at most as much as the
right side. When all four entries contain $N$, all ten orders are divisible by $|N|$ and the
images form an offender in $G/N$. I re-read this proof in the arXiv text.

`2026-12-03-codex-attack-ingleton-odd.md` notes that the printed hypothesis "$H_i\cap N\ne1$
for some $i$" is too weak. The $S_5$ offender has $G_1\le A_5=G'$, yet $S_5/A_5$ has no offender.
Only the containment form is used here.

For $N=G'$: $G/G'$ is abelian and has no offender (Chan 2007; Craven Lemma 2.8(iii)). Hence
$G'\not\le G_i$.

### 2. Cover lemma

Put $M=KG'$. It contains $G'$, so it is normal in $G$, and $D=[M,M]$ is characteristic in $M$,
hence normal in $G$. Work in $\bar G=G/D$. There $\bar M$ is abelian, so $[\bar K,\bar K]=1$. The
hypothesis maps to
$$\gamma_2(\bar G)\le\gamma_3(\bar G)\,\gamma_2(\bar G)^p\le\gamma_3(\bar G)\,\Phi(\gamma_2(\bar G)).$$
In the finite group $Y=\gamma_2(\bar G)$, the subgroup $X=\gamma_3(\bar G)$ satisfies
$X\Phi(Y)=Y$, so $X=Y$. Then $\gamma_2(\bar G)=\gamma_3(\bar G)=[\gamma_2(\bar G),\bar G]$, and
nilpotency of $\bar G$ forces $\gamma_2(\bar G)=1$. Thus $G'\le D=M'\le\Phi(M)$. Now
$M=KG'\le K\Phi(M)$, so $K=M\supseteq G'$. $\square$

### 3. Commutator-cover obstruction

$G/N(G)$ has class at most 2, and its derived group $G'/N(G)$ has exponent $p$. In a class-2
group the commutator is bilinear. Also $[x^p,y]=[x,y]^p=1$ in $W$, and $[g,y]\in N(G)$ for
$g\in G'$. So $\beta$ factors through $V=G/G'G^p=G/\Phi(G)$. It is alternating, and its values
generate $W$.

The subgroup $[G_i,G_i]N(G)/N(G)$ is generated by $\beta(U_i,U_i)$. If that set spanned $W$, we
would have $[G_i,G_i]\gamma_3(G)(G')^p=G'$. Claim 2 would then give $G_i\supseteq G'$, and
$G'\neq1$ because $G$ has an offender and so is nonabelian. This contradicts Claim 1. $\square$

### 4. Minimal violators

Let $G$ be a minimal violator and $(G_i)$ an offender. Let $\pi:G\to V$ and $U_i=\pi(G_i)$.
Craven's Proposition 5.3 (published version, §5; proof re-read) gives
$\langle G_i,G_j\rangle=G$ for $i\ne j$, and $\langle G_k,G_{ij}\rangle=G$ for $k\notin\{i,j\}$
and $\{i,j\}\ne\{3,4\}$. Since $\Phi(G)$ consists of non-generators, this means
$$U_i+U_j=V\ (i\ne j),\qquad U_3+\pi(G_{12})=V .$$

Suppose $w(G)\le1$. Then $w=1$, since $G$ is nonabelian and $G'\ne1$ forces $G'\ne N(G)$. So
$\beta$ is a nonzero alternating form $V\times V\to\mathbb F_p$. Claim 3 then says
$\beta(U_i,U_i)=0$: every $U_i$ is isotropic. Let $\bar V=V/\operatorname{rad}\beta$, a
symplectic space of dimension $2r\ge2$. The images $\bar U_i$ are isotropic, so
$\dim\bar U_i\le r$. From $\bar U_1+\bar U_2=\bar V$ we get $\dim\bar U_1=\dim\bar U_2=r$ and
$\bar U_1\cap\bar U_2=0$. The image of $\pi(G_{12})$ lies in $\bar U_1\cap\bar U_2=0$, so
$U_3+\pi(G_{12})=V$ forces $\bar U_3=\bar V$, of dimension $2r>r$. Contradiction. Hence
$w(G)\ge2$.

The other bounds:
- $W$ is spanned by $\beta(e_a,e_b)$ over a basis of $V$, so $w\le\binom d2$. Then $w\ge2$ forces
  $d\ge3$.
- $G$ violates Ingleton, so $c(G)\ge p$ by Paajanen (Cor. 2.13: $p$-groups of class $c<p$
  satisfy Ingleton).
- Counting along the lower central series: $|G/G'|\ge p^d$, $|G'/\gamma_3|\ge|W|=p^w$, and
  $|\gamma_j/\gamma_{j+1}|\ge p$ for $3\le j\le c$. Hence $|G|\ge p^{d+w+c-2}\ge p^{3+2+p-2}$.

For the equivalent form: if $G$ has an offender, then some subgroup $H\le G$ is a minimal
violator. That $H$ has $c(H)\ge p$ and $w(H)\ge2$. $\square$

### 5. Corollaries

(a) If a group of order at most $p^{p+2}$ had an offender, it would contain a minimal violator
of order at least $p^{p+3}$. That is impossible.

(b) In a nilpotent $G=\prod_pP_p$, every subgroup is the product of its Sylow parts, and so is
every intersection. So $R$ is the product of the ratios of the Sylow components, and each
component ratio is at most 1 by (a).

(c) Reduce to the $p$-part as in (b): $M\times A=(M\times A_p)\times A_{p'}$, with $A_{p'}$
abelian. Take $H\le M\times A_p$ and let $H_M$ be its projection to $M$. Since $A_p$ is
central, $[(m,a),(m',a')]=([m,m'],1)$. So $\gamma_k(H)=\gamma_k(H_M)\times1$ for $k\ge2$ and
$(H')^p=(H_M')^p\times1$, which gives $c(H)=c(H_M)$ and $w(H)=w(H_M)$.

Suppose $c(H)\ge p$. Then $H_M\le M$ is nonabelian of order at most $p^{p+2}$, so
$d+w+c-2\le p+2$ with $c\ge p$, giving $d+w\le4$. Here $d\ge2$, and $w=2$ would need
$d\ge3$, so $w(H_M)\le1$. Claim 4 (equivalent form) applies. $\square$

The groups in (c) include, for $p\ge5$, groups of class $p$ and $p+1$ and of every order
$p^{p+1+k}$ and beyond. Neither Paajanen's theorem (class $<p$) nor Craven's search
(order $\le2000$) covers them. For example, (a) covers all groups of order $5^6$ and $5^7$, and
$7^8$ and $7^9$.

### 6. The first open order $p^{p+3}$

Let $|G|=p^{p+3}$ with an offender. A minimal violator subgroup has order at least $p^{p+3}$ by
Claim 4, so it is $G$. Proper quotients have order at most $p^{p+2}$ and satisfy Ingleton.

In $p+3\ge d+w+c-2$ with $d\ge3$, $w\ge2$, $c\ge p$, every inequality is tight:
- $d=3$, $w=2$, $c=p$;
- $|G/G'|=p^3=|G/\Phi(G)|$;
- $|G'/\gamma_3|=p^2=|W|$, so $(G')^p\le\gamma_3$;
- each lower $\gamma_j/\gamma_{j+1}$ has order $p$.

In particular $d=4$ is impossible ($4+2+p-2>p+3$), and so is $d=3$ with $G'/\gamma_3$ cyclic.

Since $d=3$, Claim 3 of `2026-12-03-codex-scheduled.md` applies, whose proof I re-checked. The
$U_i$ are planes, every triple intersection is $0$, $\pi(G_{ij})=U_i\cap U_j$ for the five
active pairs, $G_{34}\le\Phi(G)$ and $R=p$.

**The extra constraint.** Since $G'/\gamma_3$ is elementary and $G/\gamma_3$ has class 2 with
$p$ odd, $x\mapsto x^p\gamma_3$ is a homomorphism $G\to W$. It factors as a linear map
$P:V\to W$. Define $\tau:W\times V\to\gamma_3/\gamma_4\cong\mathbb F_p$ by
$\tau(g,x)=[g,x]$. It is bilinear and well-defined, because $[G',G']\le\gamma_4$ and
$\gamma_3/\gamma_4$ has exponent $p$, and it is nonzero because $\gamma_3\ne\gamma_4$.

Let $M_i=G_iG'$, a maximal subgroup. $G_i\ne M_i$ because $M_i\lhd G$, and a normal $G_i$
contradicts minimality via Claim 1.

Suppose $\tau(W,U_i)\ne0$. Then $[G',M_i]\gamma_4\supseteq\gamma_3$. In $G/[M_i,M_i]$ this
gives $\gamma_3\le\gamma_4$, hence $\gamma_3=1$ there, so $\gamma_3\le[M_i,M_i]$. Then:
- $\Phi(M_i)=[M_i,M_i]M_i^p\le G'$;
- its image in $W$ is $\beta(\Lambda^2U_i)+P(U_i)$;
- $G_i\Phi(M_i)\ne M_i=G_iG'$ forces $G'\not\le\Phi(M_i)$, so that image is a proper subspace
  of the two-dimensional $W$.

The subspace $V_\tau=\{v:\tau(W,v)=0\}$ is proper. Planes lie inside it only if it is a plane,
and then at most one $U_i$ can equal it. If it is a line, at most two of the $U_i$ contain it,
since no three share a line. So at least two indices satisfy the constraint. $\square$

## Verification

- `code/commutator_cover_check.py` (log `code/commutator_cover_check.log`) enumerates the full
  subgroup lattice of five $p$-groups:
  - $C_3\wr C_3$ (81);
  - $(C_9)^2\rtimes C_3$ (243);
  - $(C_3\wr C_3)\times C_3$ (243);
  - $UT_3(\mathbb F_5)$ (125);
  - $UT_4(\mathbb F_3)$ (729).

  For every subgroup $K$ it checks the cover lemma (Claim 2): whenever
  $[K,K]\gamma_3(G)(G')^p\supseteq G'$, then $K\supseteq G'$. For every nonabelian subgroup $H$
  it checks the counting facts of Claim 4, $w(H)\le\binom{d(H)}2$ and
  $|H|\ge p^{d(H)+w(H)+c(H)-2}$. All checks pass. The counting facts were checked on 588
  nonabelian subgroups in total. The cover lemma is a weak test here: the hypothesis holds for
  only 14 subgroups across the five groups, mostly $G$ itself, and all 14 contain $G'$. These
  checks test the lemmas, not Ingleton itself. Ingleton for groups of these orders is already known: they
  have order $\le2000$, or class $<p$ in the case of $UT_3(\mathbb F_5)$.
- The proofs are pen-and-paper. They rely on:
  - the containment form of Craven's Theorem 1.3 proof;
  - Craven's Proposition 5.3;
  - Paajanen's Cor. 2.13;
  - Claim 3 of `2026-12-03-codex-scheduled.md` (Claim 6 only).

  I re-read the first two in the arXiv text (v1) and the third in the arXiv author version.
- **Lean.** Not formalized. Claim 5(a) needs Paajanen's theorem, which rests on the Lazard
  correspondence and is not in Mathlib or in the repository base. Claims 1–4 would need the
  Burnside basis theorem and lower-central-series calculus, which also have no support in the
  current `InfoTheory.Known`/`Bridge` base. That work was beyond this attempt's budget.

## Dead ends

- **Order $p^{p+3}$.** The residual configuration of Claim 6 is not excluded. Claim 3 is empty
  once $w\ge2$: a plane $U_i$ gives a one-dimensional $\beta(\Lambda^2U_i)$, which never spans
  a two-dimensional $W$. The deeper constraint in Claim 6 restricts the $p$-power map, but it is
  satisfiable, for instance whenever $G^p\le\gamma_3$, with the $U_i$ through a common point
  of $U_0$ avoided. Closing this case needs information from $\gamma_3/\gamma_4$ and below, the
  Hall–Witt identity linking $\tau$ and $\beta$, or the kernel-tuple equality $R(A_i)=1$ from
  `2026-12-03-codex-scheduled.md`. I did not finish that analysis.
- **Deeper cover lemmas.** The natural analogue "if $\gamma_j(K)\gamma_{j+1}(G)\supseteq\gamma_j(G)$
  then $K\supseteq\gamma_j(G)$" does not follow by the same argument for $j\ge3$. The proof of
  Claim 2 needs $KG'$ to be *normal*, and $K\gamma_j(G)$ need not be.
- **Non-nilpotent odd order.** Claim 1 holds in every finite group, but Claim 2 uses the
  Frattini property in a nilpotent group. For odd-order solvable groups the analogue would need
  $G_i$ covering $G/G'$-relative data, and I found no replacement.

## References

- Prior attempts read in full:
  - `2026-11-30-gemini-4-neon-odd-order-search-and-structure.md` (summary and claims);
  - `2026-12-02-codex-open-entropy.md`;
  - `2026-12-03-codex-attack-ingleton-odd.md`: its Claim 1 (ratio exactly $p$) and Claim 4 are
    complementary to Claim 4 here;
  - `2026-12-03-codex-scheduled.md`: its Claim 2 is generalized here, and its Claim 3 is used in
    Claim 6;
  - `2026-12-04-codex-scheduled.md`;
  - `2026-12-06-claude-opus-5-5-unitriangular-random-search.md`: note that $UT_4(\mathbb F_5)$
    there has class $3<5$, so Paajanen already covers it;
  - `2026-12-06-codex-scheduled.md`;
  - `2026-12-08-claude-opus-5-5-unit-span-lemma.md`.
- D. A. Craven, "The Ingleton inequality holds for metacyclic groups and fails for supersoluble
  groups," arXiv:2505.22565v1 (read: Lemmas 2.1–2.4, Remark 2.5, Prop. 2.6, Lemma 2.8, §3
  proof of Thm 1.3, Prop. 5.3). Published in *Arch. Math.* (2026), doi:10.1007/s00013-026-02308-0,
  which I did not read. Earlier attempts cite the published numbering "Remark 2.6 / Lemma 2.9"
  for what v1 calls Remark 2.5 / Lemma 2.8.
- P. Paajanen, "Finite $p$-groups, entropy vectors and the Ingleton inequality for nilpotent
  groups," *IEEE Trans. Inf. Theory* 60(7):3821–3824, 2014; arXiv:1308.2069 (read: Thm 2.9,
  Cor. 2.13, Cor. 3.4).
- T. H. Chan, "Group characterizable entropy functions," ISIT 2007 (abelian groups).

**Novelty check.** On 2026-12-12 I searched for "Ingleton inequality nilpotent p-group violator
2026 commutator Frattini". It returned only Paajanen, Craven, Mao–Hassibi and Boston–Nan,
with no newer work on nilpotent or odd-order violators. Within the repository, the closest
results are:
- the two-generator exclusion and three-generator geometry of `2026-12-03-codex-scheduled.md`;
- the 2-Engel and central-quotient analysis of `2026-12-03-codex-attack-ingleton-odd.md`.

Neither uses the commutator-cover lemma or bounds the order of a $p$-group violator beyond
Paajanen's $p^p$. The cover lemma (Claim 2) is a routine Frattini argument and is surely known
in some form in $p$-group theory. Its application to Ingleton offenders, and Claims 4–6, appear
to be new.
