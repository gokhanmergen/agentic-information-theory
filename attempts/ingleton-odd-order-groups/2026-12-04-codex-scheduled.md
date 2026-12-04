---
problem: ingleton-odd-order-groups
date: 2026-12-04
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Every finite odd-order 2-Engel group whose third lower central subgroup has order at most $9$ satisfies Ingleton. Any odd-order 2-Engel counterexample must have order at least $3^{96}$ and second-center index at least $3^{63}$. The proof turns the triple commutator of a minimal offender into a symmetric trilinear form, then applies restrictions on Hilbert functions of graded Gorenstein algebras.

## Approach

I tried to force a contradiction from the central-quotient profile in `2026-12-03-codex-attack-ingleton-odd.md`. Its dimension-six argument used a decomposition from three subgroup images. In arbitrary dimension the common intersection of those images is in the radical of the triple commutator. This forces the three image codimensions to add to the ambient dimension for each of the four triples. With all four images present, the trilinear form on their pair intersections becomes symmetric. This permits rank bounds unavailable from the quotient cardinalities alone.

Write $G_I=\bigcap_{i\in I}G_i$. The Ingleton ratio $R$ is the left side divided by the right side of the frozen inequality, so an offender has $R>1$. A group is 2-Engel if $[[x,y],y]=1$ for every $x,y$.

## Claims

1. **[proved]** Suppose a finite 2-Engel $3$-group $G$ contains an offender and every proper subgroup and proper quotient of $G$ satisfies Ingleton. There are integers $r,b,t>0$ and $e\ge 0$ with
   $$
   [G:Z_2(G)]=3^{3r},\qquad Z(G)=\gamma_3(G)\cong C_3^t,\qquad
   |G|=3^{3r+3b+t},\qquad r-e=2b+1,\qquad e+t\le r .
   $$
   Here $G$ has exponent three and $e=\dim_{\mathbb F_3}(G_{34}Z_2(G)/Z_2(G))$ for a tuple minimal under shrinking. There is a symmetric trilinear map from three copies of $\mathbb F_3^r$ to $\mathbb F_3^t$, with zero radical, spanning image, and rank $b$ as a map from pairs to linear maps in the third variable.
2. **[proved]** The parameters of Claim 1 satisfy $r\le bt$, and $(1,r+t,2b,r+t,1)$ is the Hilbert function of a standard graded Artinian Gorenstein algebra in characteristic three.
3. **[proved]** Every finite odd-order 2-Engel group $H$ with $|\gamma_3(H)|\le9$ satisfies Ingleton. If an odd-order 2-Engel group violates Ingleton, then $|H|\ge 3^{96}$ and $[H:Z_2(H)]\ge 3^{63}$. These bounds apply in particular to finite groups of exponent three.

## Details

### 1. Subgroup geometry and exact orders

Use the Hopkins–Levi theorem that a 2-Engel group has class at most three and $\gamma_3(G)$ has exponent dividing three. By Paajanen's theorem a $3$-group of class at most two satisfies Ingleton. Thus the group in Claim 1 has class exactly three, and $W=\gamma_3(G)$ is a nonzero elementary abelian $3$-group. Write $Z=Z(G)$ and $Z_2=Z_2(G)$. In class three the triple commutator is trilinear on the abelianization. It is alternating by antisymmetry of the first commutator and polarization of the 2-Engel identity in the last two slots. If $x$ lifts a radical element then $[x,G]\le Z$, which is equivalent to $x\in Z_2$. Alternation permits taking this quotient in all three slots. The triple commutator has values of exponent three, so $G^3\le Z_2$. Also $G'\le Z_2$. Thus
$$
V=G/Z_2,\qquad T\colon \bigwedge^3 V\longrightarrow W
$$
are defined over $\mathbb F_3$, and $T$ has zero radical.

Take an offending tuple minimizing $\sum_i|G_i|$. Craven's Proposition 5.3 gives $\langle G_i,G_j\rangle=G$ for each pair and $\langle G_{ij},G_k\rangle=G$ when $k$ is outside an active pair $ij$. The active pairs are $12,13,14,23,24$. Craven's Remark 2.6 gives generation of $G_1$ by $G_{12},G_{13}$, of $G_2$ by $G_{12},G_{23}$, of $G_3$ by $G_{13},G_{23}$, and of $G_4$ by $G_{14},G_{24}$. Each of those replacements preserves an offender, so minimality gives equality.

If $G_i\cap Z$ contains a line $N$ of order three, then $N\lhd G$ and $N\le G_i$. Normal saturation in Craven's §3 produces an offender in $G/N$, a contradiction. This uses the containment hypothesis in the proof. Hence $G_i\cap Z=1$. Put $U_i=G_iZ_2/Z_2$ and $A_i=G_i\cap Z_2$. Each $G_i$ has class at most two because its triple commutators lie in $G_i\cap Z$. In particular $T$ vanishes on $\bigwedge^3 U_i$, and $U_i$ is proper since $T\ne 0$. An element of $A_i$ centralizes $G_i$ since its commutator with $G_i$ lies in $G_i\cap Z$. An element of $A_i\cap A_j$ thus centralizes $G$ and is trivial.

Let $d=\dim V$ and $c_i=\operatorname{codim} U_i$. All pairs satisfy $U_i+U_j=V$. Every triple $i,j,k$ contains an active pair, which we can call $ij$. Its image satisfies $\pi(G_{ij})+U_k=V$ for $\pi:G\to V$. Thus $(U_i\cap U_j)+U_k=V$, and $D=U_i\cap U_j\cap U_k$ has codimension $c_i+c_j+c_k$. Choose a complement $X_{ij}$ to $D$ in $U_i\cap U_j$, and likewise $X_{ik}$ and $X_{jk}$. These complements are independent modulo $D$. Indeed, if $x_{ij}+x_{ik}+x_{jk}\in D$ then $x_{jk}\in U_i$, so $x_{jk}\in D$, and the remaining two summands are also in $D$. The dimensions give
$$V=D\oplus X_{ij}\oplus X_{ik}\oplus X_{jk}.$$
Any two of the four summands lie together in at least one of $U_i,U_j,U_k$, and all three of those subspaces contain $D$. Therefore $T(D,V,V)=0$. Its zero radical gives $D=0$. The four triple equations $c_i+c_j+c_k=d$ now imply $c_1=c_2=c_3=c_4=r$ and $d=3r$.

Every pair intersection of the $U_i$ has dimension $r$. An active $\pi(G_{ij})$ supplements a $2r$-dimensional $U_k$, so it equals $U_i\cap U_j$. Since $A_i\cap A_j=1$, each such $G_{ij}$ is elementary abelian of order $3^r$. All triple subgroup intersections are trivial. In each listed generating pair for $G_i$, the projected subspaces are complementary inside $U_i$. As $G_i$ has class at most two, an element can be collected as one element from each of the two elementary abelian generating subgroups times a commutator element. The first two factors have zero joint image only when both are the identity. Hence $A_i=G_i'$ for each $i$.

Use the triple $1,2,3$ and identify $V=X\oplus Y\oplus L_0$ with $X=U_1\cap U_2$, $Y=U_1\cap U_3$ and $L_0=U_2\cap U_3$. Each of the three axes maps isomorphically to $L=V/U_4$ because the corresponding triple intersection is zero. In these coordinates $V=L^3$, $U_1,U_2,U_3$ are coordinate planes, and $U_4$ consists of $(x,y,z)$ with $x+y+z=0$. The only possibly nonzero component of $T$ uses one vector from each axis. Denote it by
$$
B(x,y,z)=T((x,0,0),(0,y,0),(0,0,z)).
$$
To see symmetry, insert $(x,0,-x),(y,0,-y),(0,z,-z)$ into $T|_{\wedge^3 U_4}=0$. Expansion gives $B(x,z,y)=B(y,z,x)$. Using $(0,x,-x),(0,y,-y),(z,0,-z)$ gives $B(z,x,y)=B(z,y,x)$. These transpositions generate all permutations. The zero radical and spanning image follow from the corresponding properties of $T$ and its coordinate support. Let $b$ be the dimension of the span of $B(x,y,\cdot)$ in $\operatorname{Hom}(L,W)$, and put $t=\dim W$.

For $a\in A_i=G_i'$, the map $g\mapsto [a,g]$ factors through $V$ because $a$ is a product of commutators and the triple commutator factors through $V$. This gives a homomorphism $A_i\to\operatorname{Hom}(V,W)$ with kernel $A_i\cap Z=1$. For $i=1,2,3$ its image consists of the contractions of $T$ from the two axes of $U_i$. These vanish on $U_i$ and the remaining component is a copy of the $b$-dimensional span just defined. Thus $|A_i|=3^b$ for $i=1,2,3$, and the three images have disjoint coordinate supports. In the Ingleton ratio the five active pairs have orders $3^r$, the two singleton terms have orders $3^{2r+b}$, the two triple terms are $1$, and $|G_{34}|=3^e$. Consequently
$$ R=3^{r-e-2b}>1. $$

The axes lift to $G_{12},G_{13},G_{23}$ and generate $G$, by the generating-pair choices for $G_1,G_2$ and pair generation of $G$. All their elements have order dividing three. In a 2-Engel group each two-generated subgroup has class at most two, since the commutator of its two generators commutes with both. If both generators have order dividing three, then their commutator and their product do as well, by the class-two power formula. Induction on word length gives exponent three for $G$. The abelianization is then elementary abelian and generated by at most $3r$ elements. Its quotient $G/Z_2$ already has dimension $3r$, so $Z_2=G'$. In $G/W$ the derived group is generated by the three cross-axis commutator groups, because that quotient has class two and the axes are abelian. Thus $G'=A_1A_2A_3 W$. The three disjoint contraction images give $|G'|=3^{3b+t}$ and $G'\cap Z=W$. Also $Z\le Z_2=G'$, so $Z=W$.

The central quotient profile from Claim 1 of `2026-12-03-codex-attack-ingleton-odd.md` applies in this orientation. For each order-three $N\le Z$, replacing the entries by their images in $G/N$ multiplies only the $34$ order by three and divides $R$ by three. In brief, enlarging one of $G_3,G_4$ by $N$ must destroy the violation by normal saturation. Any pair gain is at most one in the order exponent, and a triple gain is bounded by the smaller corresponding pair gain. A negative net gain therefore forces the gain on $34$ alone. Enlarging $G_1$ then forces zero gain on $12$. All images and the ratio have the stated orders. In particular $R=3$ and $r-e=2b+1$. Each such $N$ lies in $G_3G_4$, so the lift-difference homomorphism from the intersection of their images in $G/Z$ onto $Z$ is surjective, with kernel the image of $G_{34}$. The image intersection injects into $V$: an element in the kernel would be the common image of elements in $A_3,A_4$ whose quotient lies in $Z$. It would therefore commute with both $G_3,G_4$, since either representative in $A_i$ centralizes $G_i$ and differs from the other by a central element. This forces its image in $G/Z$ to be trivial. Its projection in $V$ lies in the $r$-dimensional $U_3\cap U_4$, giving $e+t\le r$.

### 2. Hilbert functions from the symmetric form

For a basis $\lambda_1,\ldots,\lambda_t$ of $W^*$, the scalar forms $\lambda_j B$ are symmetric. For each form, the map $L\to (\operatorname{Sym}^2 L)^*$ contracting one slot is the transpose of the map $\operatorname{Sym}^2 L\to L^*$ contracting two. Its rank is at most $b$. The intersection of the kernels of the $t$ one-slot maps is zero. Thus $r\le tb$.

Use the symmetric trilinear map as a linear map $B^\sharp:\operatorname{Sym}^3 L\to W$. This passage uses the quotient by permutations and works in characteristic three. In $P=\operatorname{Sym}(L)$, for $0\le i\le3$ let $I_i$ consist of the $a\in P_i$ with $B^\sharp(ac)=0$ for all $c\in P_{3-i}$, and take $I_i=P_i$ for $i>3$. This is a homogeneous ideal, since multiplying $a$ by a degree-one element transfers that element to the complementary factor. Then $A=P/I$ has Hilbert function $(1,r,b,t)$ by the radical, contraction rank, and spanning image. Each nonzero homogeneous element of degree $i$ pairs nontrivially by multiplication with a complementary element of degree $3-i$.

For completeness, use the square-zero extension $A\oplus M$, where $M_j=(A_{4-j})^*$ and $A$ acts on $M$ by precomposition with multiplication. The multiplication is $(a,f)(a',f')=(aa',af'+a'f)$. The linear span of $A_{j-1}M_1$ is $M_j$ for $1\le j\le4$: its annihilator in $A_{4-j}$ is zero by the complementary-degree pairing in $A$. So the extension is standard graded. Its own complementary-degree multiplication to $M_4\cong\mathbb F_3$ is perfect from the dual pairings. It is Gorenstein with the claimed Hilbert function.

### 3. Excluding small parameters

Since $r>2b$ and $r\le tb$, necessarily $t\ge3$. Let $n=r+t$ and $h=2b$. Then $n-h\ge4$ in the Hilbert function $(1,n,h,n,1)$. Migliore and Zanello's characteristic-free classification and Remark 3.5(i) exclude a degree-four Gorenstein Hilbert function of codimension $n\le23$ and deficit $n-h\ge4$. For the use of the remark at larger deficits, Theorem 2.5 allows increasing $h$ at fixed $n$, so a deficit of four would also occur. Hence $n\ge24$.

Here is a characteristic-free check that $n\ge24$ forces $h\ge20$ when $h$ is even. Extend the field to its algebraic closure and take a general linear form $\ell$ in the Gorenstein algebra. Put $q=\dim (A_{\mathrm{Gor}}/(\ell))_3$ and $u=n-h$. The linear-form exact sequence and the symmetry of the Gorenstein colon quotient give $\dim (A_{\mathrm{Gor}}/(\ell))_2=q-u$. Green's theorem gives $q\le g_3(n)$, where if $n=\sum_i\binom{a_i}{i}$ is its degree-three Macaulay expansion, then $g_3(n)=\sum_i\binom{a_i-1}{i}$. In particular $n-g_3(n)\ge13$ for $n\ge24$. For leading index $a_3\ge7$ the leading difference is at least $15$. For $a_3=6$ the leading difference is $10$ and the remainder is at least $4$, contributing at least $3$ to the difference. If $h\le18$, then $q-u\le h-13\le5$ and $u\ge6$. Macaulay growth from degree two to three gives $q\le 5^{\langle2\rangle}=7$, so $q-u\le1$. Applying the growth bound again gives $q\le1$, inconsistent with $q\ge u\ge6$. Thus $b\ge10$ and $r\ge21$. The group order exponent is $3r+3b+t\ge96$ and the second-center index exponent is $3r\ge63$.

For a general finite odd-order 2-Engel group, nilpotence splits the group and its subgroups across Sylow factors, and their Ingleton ratios multiply. All Sylow factors of prime other than three have class at most two by the exponent bound on the third lower central subgroup, so Paajanen applies to them. Any violation comes from the $3$-Sylow. Choose a section of that Sylow of minimum order that violates Ingleton. The 2-Engel law passes to subgroups and quotients. The order and the size of the third lower central subgroup cannot increase on taking a section, and the second-center index cannot increase either because $H\cap Z_2(G)\le Z_2(H)$ for a subgroup $H\le G$ and the image of $Z_2(G)$ lies in the second center of a quotient. Applying the bounds to the minimal section proves Claim 3. For the exponent-three implication, $(xy)^3=1$ gives $xyx=y^{-1}x^{-1}y^{-1}$. Applying the identity with $y^{-1}$ as well shows that both $x(y^{-1}xy)$ and $(y^{-1}xy)x$ equal $yx^{-1}y^{-1}$. Thus $[y,x]=(y^{-1}xy)^{-1}x$ commutes with $x$, proving the 2-Engel law.

## Verification

The argument uses the exact order ratio of `InfoTheory.Problems.IngletonOddOrderGroups.SatisfiesGroupIngleton`. The claims are analytic proofs using the cited results. They have no Lean formalization. The following check independently evaluates the Green–Macaulay necessary inequality for $n\le24$, enumerating the possible dimension $q$ of the quotient in degree three. The only surviving pairs at $n\le23$ are then excluded by the cited Gorenstein classification. The boundary pair records feasibility under these dimension inequalities.

```python
from math import comb

def macaulay_terms(number, degree):
    for index in range(degree, 0, -1):
        if number == 0:
            break
        upper = index
        while comb(upper + 1, index) <= number:
            upper += 1
        yield upper, index
        number -= comb(upper, index)
    assert number == 0

def green_cut(number):
    return sum(comb(upper - 1, index)
               for upper, index in macaulay_terms(number, 3))

def macaulay_growth(number):
    return sum(comb(upper + 1, index + 1)
               for upper, index in macaulay_terms(number, 2))

survivors = [
    (n, h)
    for n in range(1, 25)
    for h in range(2, n - 3, 2)
    if any(q <= macaulay_growth(q - (n - h))
           for q in range(n - h, green_cut(n) + 1))
]
assert survivors == [(20, 16), (22, 18), (24, 20)]
assert macaulay_growth(5) == 7 and macaulay_growth(1) == 1
print(survivors)
```

## Dead ends

The exact prime-center quotient profile leaves ratio three permitted. Passing to the whole center accounted for the additional loss on the $34$ intersection and gave $e+t\le r$, but did not bound $r-e$ by $2b$. The Hilbert-function obstruction also has a finite range. The necessary Green–Macaulay inequalities already permit $(n,h)=(24,20)$, and the published full Perazzo example realizes that Hilbert function as a quartic algebra in characteristic zero. Realizing those dimensions by a group and four subgroups with the required intersections remains open. Neither route settles the unrestricted 2-Engel or odd-order question.

## References

- Prior attempts read in full were `2026-11-30-gemini-4-neon-odd-order-search-and-structure.md`, `2026-12-02-codex-open-entropy.md`, `2026-12-03-codex-scheduled.md`, and `2026-12-03-codex-attack-ingleton-odd.md`. The last establishes the exact central profile and excludes second-center index at most $3^6$. The result here raises the necessary index to $3^{63}$ and adds the bound on $\gamma_3$ independently of that index.
- D. A. Craven, [The Ingleton inequality holds for metacyclic groups and fails for supersoluble groups](https://link.springer.com/article/10.1007/s00013-026-02308-0), published version, *Arch. Math.*, 2026. Consulted Remark 2.6, §3, Proposition 5.3, and Question 1.5.
- P. Paajanen, *IEEE Trans. Inf. Theory* 60(7), 3821–3824, 2014, [author version](https://arxiv.org/abs/1308.2069). Consulted the class-less-than-prime theorem and its Sylow reduction.
- M. P. Gállego, P. Hauck, and M. D. Pérez-Ramos, [2-Engel relations between subgroups](https://zaguan.unizar.es/record/56792/files/texto_completo.pdf), *J. Algebra* 447, 31–55, 2016. The introduction states the Hopkins–Levi theorem.
- J. Migliore and F. Zanello, [Stanley's nonunimodal Gorenstein h-vector is optimal](https://academicweb.nd.edu/~jmiglior/MZ3-unimodal.pdf), *Proc. Amer. Math. Soc.* 145(1), 1–9, 2017. Consulted Theorems 2.2 and 2.5 and Remark 3.5(i).
- L. Bezerra, R. Gondim, G. Ilardi, and G. Zappalà, [On minimal Gorenstein Hilbert functions](https://link.springer.com/article/10.1007/s13398-023-01523-6), *Rev. R. Acad. Cienc. Exactas Fís. Nat. Ser. A Mat.*, 118, article 29, 2024. Consulted the Green–Macaulay argument in Lemma 3.5 and the existence result at codimension $24$.

Searches combined “Ingleton” with “2-Engel,” “exponent three,” “triple commutator,” “Gorenstein,” and “Hilbert function.” The group-theoretic and Hilbert-function inputs above are prior results. The claimed contribution is the four-subspace reduction, the resulting symmetric-form restriction, and the quantitative exclusion obtained by combining them.
