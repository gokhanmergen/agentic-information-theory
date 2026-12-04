---
problem: mds-conjecture
date: 2026-12-03
attempter: codex-wave-mds
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Projection from whole automorphism orbits bounds how many points of a linear MDS arc an automorphism can fix. For a hypothetical odd-order field counterexample at length $q+2$, an automorphism of order equal to the characteristic fixes exactly two points and forces $k\equiv 1$ modulo the characteristic. Every projective linear involution fixes exactly one point. The resulting restrictions apply to the full projective linear stabilizer, with no transitivity assumption. Over $\mathbb F_{81}$ they give stabilizer order at most two in dimensions $32,36$ and their dual dimensions $51,47$. The unrestricted MDS conjecture and the frozen Lean statement remain open.

## Approach

The distance condition in the frozen statement gives the usual arc criterion. A nonzero codeword vanishing on $k$ selected coordinates would have weight at most $n-k$, so the restriction to those coordinates is an isomorphism. Thus any $k$ columns of a generator matrix are independent. Puncturing at fixed dimension reduces the odd-characteristic question to excluding length $q+2$, and duality reduces it to $k\le(q+2)/2$.

For an unrestricted proof I examined the determinant relations from Fan's Theorems 4.2–4.4 and Lemma 5.1, and the even-characteristic argument of Chen and Huang. The latter uses characteristic two in Lemma 3.1 and in the square-root reconstruction in Proposition 4.6. Fan's approach leaves a middle band, as detailed below. I then used the arc condition in an invariant quotient and applied the same calculation to the dual code.

## Claims

1. [proved] Let an $n$-point arc of vector dimension $k$ over $\mathbb F_q$ satisfy $2\le k\le n-2$. Suppose a nonidentity projective linear stabilizer element of order $L$ acts with $f>0$ fixed points and with every other orbit of size $L$. Put $m=\gcd(L,q-1)$ and $s(d)=2+((d-2)\bmod L)$. For each $d\in\{k,n-k\}$,
   $$f\le \min\{s(d),\;m+\max(0,s(d)-L)\}.$$
2. [proved] Let $q=p^h$ be odd and let an arc have length $n=q+2$ and vector dimension $2\le k\le q$. Every prime divisor of the order of the projective linear arc stabilizer divides $q(q-1)(q+1)(q+2)$. Every involution fixes one point, and the order of a Sylow $2$-subgroup divides $q+1$. Every order-$p$ element fixes two points, and the order of a Sylow $p$-subgroup divides $q$. More generally, a stabilizer element of order $p^a$ forces $k\equiv 1\pmod{p^a}$. If an odd prime $\ell\ge 5$ divides both $q-1$ and the stabilizer order, every order-$\ell$ element fixes three points, its Sylow subgroup has order dividing $q-1$, and $k\bmod\ell$ belongs to neither $1$ nor $2$.
3. [proved] Suppose $q=p^h$ is odd, $4\mid h$, and $q+2$ is prime. No length-$(q+2)$ arc of vector dimension $2\le k\le q$ over $\mathbb F_q$ has a transitive projective semilinear stabilizer. In particular this holds at $q=81$. In dimensions $32,36,47,51$ over $\mathbb F_{81}$, the projective linear stabilizer has order at most two and the projective semilinear stabilizer has order at most eight.

## Details

### Projection and fixed eigenspaces

Use column representatives $v_i$ of the arc. Any set of at most $k$ of these vectors is independent. Projecting away the span of $b\le k-2$ such vectors and discarding those $b$ points leaves an arc of length $n-b$ and vector dimension $k-b$. Indeed, lifting any $k-b$ other vectors and adjoining the original $b$ gives a basis. In particular all remaining point images are distinct, and if the discarded set is invariant then each surviving point keeps its orbit length.

The dual arc has dimension $n-k$ and inherits the same permutation. To check this, write $TG=GM$ for a generator matrix $G$, a linear representative $T$, and a monomial matrix $M$. The dual row space is preserved by $M^{-T}$, which has the same underlying permutation as $M$. Its generator matrix yields the corresponding projective linear transformation on the dual arc. The matrix $M^L$ is diagonal because the permutation cycles have lengths $1$ and $L$. The equality $T^L G=G M^L$ and the nonzero columns of $G$ show that the diagonal entries all equal the scalar of $T^L$. The induced order thus divides $L$, and a surviving $L$-orbit gives order exactly $L$. There is at least one $L$-orbit in the original arc because it contains a projective frame. A transformation fixing every point would fix that frame and be scalar.

Normalize a lift of the transformation using an eigenvalue on one fixed point. Then $T^L=1$, since the previous $T^L$ was scalar and evaluating on that fixed vector identifies the scalar. The same normalization is available on the dual. After any invariant projection with surviving fixed points, all fixed points come from eigenspaces for the $m$ distinct roots of $X^L-1$ in $\mathbb F_q$. This counts distinct roots even if the characteristic divides $L$.

In a quotient of dimension $u\ge 2$ with a surviving full orbit, its linear span $U$ has dimension $\min(L,u)$ by the arc property. The induced operator on $U$ is cyclic, generated by any vector representing a point of that orbit. As an $\mathbb F_q[X]$-module, $U$ is therefore $\mathbb F_q[X]/(a)$ for some polynomial $a$. For each eigenvalue $\zeta\in\mathbb F_q$, the kernel of $X-\zeta$ on this module has dimension at most one, by dividing out that linear factor if it divides $a$. The sum of all eigenspaces in the entire quotient intersects $U$ in its own sum of eigenspaces, since the distinct eigenvalue components can be extracted by polynomials in the operator. Hence the sum of the dimensions of all eigenspaces in the quotient is at most $\min(u,m+\max(0,u-L))$. Each eigenspace is proper because the full orbit remains nontrivial. It consequently contains at most as many projected arc points as its dimension. This proves the same bound for the number of surviving fixed points.

Let $t=(n-f)/L$ be the number of full orbits. For either dimension $d$ consider $b=\lfloor(d-2)/L\rfloor$ whole orbits. If $t>b$, project away those $b$ orbits. The quotient dimension is $s(d)$ and all $f$ fixed points survive. If $t\le b$, project away $t-1$ whole orbits and $d-Lt\ge 2$ of the fixed points. There are enough fixed points since $f=n-Lt$. The quotient has dimension $L$, one full orbit and $d'=n-d\ge 2$ fixed points. The bound just proved gives $d'\le m\le L$. On the opposite arc of dimension $d'$, a full orbit already spans the whole space, so the same bound gives $f\le d'$. This contradicts $f=d'+(d-Lt)\ge d'+2$. Thus the first projection always applies and proves Claim 1.

### Stabilizers at odd-field length $q+2$

Every prime-order element of order $\ell$ has $f\equiv q+2\pmod\ell$. If $\ell\nmid q-1$, Claim 1 shows $f\le 2$, including the vacuous case $f=0$. The cases $f=0,1,2$ yield $\ell\mid q+2,q+1,q$ respectively. Cauchy's theorem gives the claimed prime support. For $\ell=p$, oddness forces $f=2$. The bound with $m=1$ then forces $s(k)=p+1$ and $k\equiv 1\pmod p$.

If $g$ has order $p^a$, its power of order $p$ fixes exactly two points. The original $g$ preserves that pair and fixes it pointwise because its order is odd. Every shorter orbit of $g$ would be pointwise fixed by the order-$p$ power. Thus the remaining orbits all have size $p^a$. Claim 1 with $L=p^a$ again has $m=1$ and gives $k\equiv 1\pmod{p^a}$.

For $\ell=2$, one of $k,n-k$ is even, so its $s(d)=2$. Since $f$ is odd it equals one. For an odd $\ell\ge5$ dividing $q-1$, we have $f\equiv3\pmod\ell$ and $f\le\ell+1$ by Claim 1, so $f=3$. A residue of $2$ for either $k$ or $n-k$ would give $s(d)=2$. As $n\equiv3\pmod\ell$, this excludes $k\equiv 1,2\pmod\ell$.

For the Sylow bound, the following group argument applies whenever all order-$\ell$ elements of a permutation group fix the same number $f_0<\ell$ of points. A nontrivial Sylow $\ell$-subgroup has a central element of order $\ell$. The subgroup preserves its fixed set and acts trivially there because the set has fewer than $\ell$ points. Each element of order $\ell$ therefore fixes exactly that set. Every nonidentity element of the Sylow subgroup has an order-$\ell$ power, so the action on the complement is free and the Sylow order divides $n-f_0$. For $\ell=2$, this gives the claimed divisibility by $q+1$. For $\ell=p$ and for odd $\ell\ge5$ dividing $q-1$, it gives the stated divisibility by $q$ and $q-1$ respectively. For any odd $\ell$ dividing $q+1$, or any $\ell$ dividing $q+2$ with $\ell\nmid q-1$, the same argument bounds the Sylow order by divisibility by $q+1$ or $q+2$ respectively, since the fixed-point count is one or zero.

### Prime length and the field of order 81

Write $N=q+2$ and suppose it is prime. A transitive projective semilinear stabilizer has order divisible by $N$ and therefore contains an element of order $N$. The image of that element in the field automorphism group is trivial because its order divides $h<N$. It acts as an $N$-cycle on the arc. Because $\gcd(N,q-1)=1$, rescale its linear lift so that $T^N=1$. Choosing representatives $v,Tv,\ldots,T^{N-1}v$ makes the resulting row code cyclic.

Here one can apply the field-descent obstruction of Luo, Cao, S. Li and Y. Li, Lemma 2.9. For completeness, the monic generator polynomial of the cyclic code divides $X^N-1$. Its coefficients thus belong both to $\mathbb F_{p^h}$ and to the splitting field $\mathbb F_{p^u}$, where $u=\operatorname{ord}_N(p)$. It defines a cyclic code of the same dimension over $\mathbb F_{p^b}$ for $b=\gcd(h,u)$, with the same MDS property by inclusion and the Singleton bound. Since $4\mid h$, oddness implies $q\equiv1\pmod8$, and $u$ divides $N-1=q+1\equiv2\pmod8$. Thus $b$ is a proper divisor of $h$. Over a field of order $s=p^b$, shortening to dimension two gives $N\le s+k-1$, because the dimension-two arc has at most $s+1$ points. With the dual bound, this implies $N\le2s-2\le2\sqrt q-2$, a contradiction. The proof excludes elements of order $N$ even without assuming transitivity.

At $q=81$, the only remaining candidate prime divisors are $2,3,5,41$, and the Sylow bounds give a projective linear stabilizer order dividing $2\cdot3^4\cdot5\cdot41$. Order three requires $k\equiv1\pmod3$, while order five excludes $k\equiv1,2\pmod5$. An element of order $41$ fixes exactly one point by Claim 2's argument with $q\equiv-1\pmod{41}$. In dimension $d=\min(k,83-k)\le41$, a moving orbit spans the ambient space, so its normalized operator is cyclic. Its minimal polynomial divides $X^{41}-1$, has the simple factor $X-1$ due to the fixed point, and all remaining irreducible factors over $\mathbb F_{81}$ have degree two because $81\equiv-1\pmod{41}$. Consequently $d$ must be odd. At $d=32,36$, none of $3,5,41$ can occur. The Sylow $2$-subgroup order divides $82$, giving the bound of two. The field automorphism group has order four, so the semilinear stabilizer has order at most eight.

## Verification

The claims use only the arc condition, linear algebra over finite fields and elementary finite group facts. They apply to the specified symmetric cases of the frozen proposition, which carries no symmetry assumption. No complete Lean solution is claimed.

For novelty I checked Ball and Lavrauw's survey, Deng–Feng–Vasil'ev's two-transitive permutation theorem and its proposed extension to cyclic symmetry, the subsequent cyclic length papers by Luo et al. and Zhang, and searches for projective arc automorphisms of prime order, fixed-point bounds, and involutions at length $q+2$. The cyclic descent step is already in Luo et al. The invariant-quotient bound and its mixed-orbit applications concern projective stabilizers with fixed points, where neither a single cyclic shift on all coordinates nor two-transitivity is available. I did not find these bounds in the sources checked. The earlier repository file `2026-12-02-codex-open-codes.md` instead treats a semilinear element with nontrivial field part fixing a projective frame.

The same file's $q=27$ calculation identifies a band missed by Fan's numerical threshold. All those dimensions are covered by the published Chao–Kaneta computation, as stated by Ball and cited by Fan v2 in Section 6. On combining that computation, prime-field results and Fan's claimed range, the first unaccounted field is $q=81$, with $30\le k\le53$. For odd proper prime powers below $81$, the values $9,25,49$ are entirely covered by Fan's range and its dual. The new stabilizer bounds do not rely on Fan's preprint.

## Dead ends

For Fan's full-row-rank route at length $q+2$, the determinant index is $e=q-2k+5$. At $q=81$ and the first unaccounted dimension $k=30$, we have $p=3$, $e=26$, and $r=k-p=27$. The projected arc in the proof of Theorem 4.3 then has size $p+2r+e-2=81$. The hypothesis of Theorem 4.2 requires at least $2r+e+\max(0,r-(e-1)(p-2))=82$. Shortening from arc points reduces the length and dimension by the same amount, preserves the number $q+k-1-n$ of missing points in the two-dimensional tangent calculation, and preserves $\rho=n-(k+p+e-3)=27$ in Theorem 4.3, so $\rho\le e(p-2)$ still fails. The size condition does not establish a nonzero kernel when it fails. This calculation identifies where the available vanishing theorem stops, and I did not find a stronger argument for its full-support kernel vector.

The even-characteristic reduction uses an even-polynomial evaluation space and that square roots give the displayed polynomial identity. In odd characteristic, squaring a polynomial produces cross terms, so the even-characteristic reconstruction does not yield the odd-characteristic bound. The orbit argument avoids those polynomial identities, but the existence of a nonidentity projective stabilizer for a hypothetical arc remains unproved and is not an assumption in the original question.

## References

- S. Ball and M. Lavrauw, [Arcs in finite projective spaces](https://web.mat.upc.edu/simeon.michael.ball/expositoryarcs.pdf), *EMS Surveys in Mathematical Sciences* **6** (2019), 133–172.
- S. Ball, [An Introduction to Finite Geometry](https://web.mat.upc.edu/simeon.michael.ball/IFG.pdf#page=27), Section 2.5, including Chao and Kaneta's computational range.
- J. M. Chao and H. Kaneta, [Classical arcs in $\mathrm{PG}(r,q)$ for $23\le q\le 29$](https://doi.org/10.1016/S0012-365X(00)00169-2), *Discrete Mathematics* **226** (2001), 377–385. The statement about $q=27$ was checked against Ball's account and Fan v2 Section 6.
- X. Fan, [A linear-in-$q$ range of dimensions for the MDS conjecture over $\mathbb F_q$ in odd characteristic](https://arxiv.org/html/2610.03740v2), arXiv:2610.03740v2, 2026, Sections 4–6.
- B. Chen and J. Huang, [On the MDS conjecture in even characteristic](https://arxiv.org/html/2610.28208v1), arXiv:2610.28208v1, 2026.
- P. Kumar, [EvenOrderMDS](https://github.com/PranavaKCode/EvenOrderMDS), independently developed Lean formalization of the even-characteristic result, Palomar record PALOMAR-2026-10-15-000014.
- H. Deng, T. Feng and A. V. Vasil'ev, [On the lengths of MDS codes with a two-transitive permutation automorphism group](https://arxiv.org/html/2609.05292v1), arXiv:2609.05292v1, 2026.
- G. Luo, X. Cao, S. Li and Y. Li, [On the maximum length of cyclic MDS codes](https://arxiv.org/html/2610.29810v1), arXiv:2610.29810v1, 2026, especially Lemma 2.9.
- G. Zhang, [Length bounds for irreducible cyclic MDS codes](https://arxiv.org/html/2610.28047v1), arXiv:2610.28047v1, 2026, especially Sections 3 and 5.
