---
problem: mds-conjecture
date: 2026-12-11
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

In characteristic three the uniform full-row-rank range of Fan's Corollary 4.5 is sharp at **every** determinant degree $e$. One dimension beyond it, even requiring a left-kernel vector with every entry nonzero fails to exclude normal rational curves over sufficiently large extension fields.

There is also a fixed-field obstruction. At $q=81,k=30$, every normal rational subarc of each eligible size $57,\ldots,82$ defeats Chowdhury's full-row-rank test. The 83-point construction uses a larger field. Whether 83 points can form an arc of dimension 30 over $\mathbb F_{81}$ remains open.

## Approach

For the frozen `IsLinearMDSCode` predicate, restriction to any $k$ positions is injective by the weight bound and hence bijective by dimension. Thus every $k$ columns of a generator matrix are independent. Puncturing reduces a violation over an odd field to a $(q+2)$-point arc. The converse follows by the same weight argument.

I tried to exclude such arcs by strengthening the determinant vanishing step of [Fan v2](https://arxiv.org/html/2610.03740v2), §§4–5. His Lemma 5.1 supplies a left-kernel vector with full support at $e=q-2k+5$. At $q=3^h$, $h\ge2$, put $s=q/3$. His range ends at $k=s+2$. At $k=s+3$ the degree is $s-1$, so one needs the next rank case. The December 3 attempts located a one-dimension gap there. To test whether vanishing actually holds I specialized to Vandermonde columns, where the equations become interpolation identities. In characteristic three, cubing a divided difference gives a way to satisfy them simultaneously.

## Claims

Write $r=k-1$, $m=2k-3+e=2r-1+e$, and use Chowdhury's matrix $M_G^{\uparrow e}$ on an $m$-point arc of vector dimension $k$. Its rows are $r$-sets $B$, its columns disjoint pairs $(U,S)$ of sizes $e,r-1$, and the entry is
$$
 {\bf1}_{S\subseteq B}\prod_{u\in U}\det(v_u,v_B).
$$
Rows meeting $U$ give zero. Fix an order on the points throughout.

1. **[proved]** For every $e\ge0$ and $k\ge e+4$, there exists a finite field of characteristic three and an $m$-point normal rational subarc $G$ over it for which $M_G^{\uparrow e}$ has a left-kernel vector of full support. The same is true over every finite extension of that field. Combined with Fan's unrefereed Corollary 4.5, this gives the exact boundary $k\le e+3$ for full row rank uniformly over fields of characteristic three and arcs at this size. The negative direction is independent of Fan.
2. **[proved]** Over $\mathbb F_q$ with $q=3^h$, $h\ge2$, assume $k\ge s+3$, $e\ge0$ and $m\le q+1$. For **every** $m$-point normal rational subarc, the left nullity is at least $k-s-2$. Hence no eligible $e$ in [Chowdhury, Corollary 1.5](https://arxiv.org/pdf/1511.03623) can establish the MDS bound in this dimension by universal full row rank. This includes $k=s+3$ through $k=(q+3)/2$. The assertion here concerns nullity only.

## Details

### Common interpolation calculation

Use $v_x=(1,x,\ldots,x^r)$ for distinct finite parameters $x\in X$. Write
$$
 D_B(i)=\prod_{j\in B\setminus\{i\}}(i-j),\qquad
 V(B)=\prod_{i<j\text{ in } B}(j-i),\qquad P_X(T)=\prod_{i\in X}(T-i).
$$
Here $i<j$ refers to the fixed order. Choose
$$
 f(B)=\frac{V(B)^2 g(B)}{\prod_{i\in B}P_X'(i)},\qquad
 \lambda_B=V(B)^{-e} f(B).
$$
For $B=S\cup\{b\}$ the determinant with first row $v_u$ is $V(B)\prod_{i\in B}(i-u)$. After cancellation the column sum is, up to a factor independent of $b$,
$$
 \sum_{b\in X\setminus S} f(S\cup\{b\})\prod_{u\in U}(b-u).
$$
It suffices for the moments of orders $0,\ldots,e$ to vanish. In particular, if
$$
 \prod_{i\in S}(b-i)^2 g(S\cup\{b\})=H_S(b)
$$
for a polynomial vanishing on $S$ with $\deg H_S+e\le |X|-2$, we are done. Indeed $\sum_{b\in X}L(b)/P_X'(b)=0$ for $\deg L\le |X|-2$ by taking the leading coefficient in Lagrange interpolation.

### 1. A full-support family

Start over the rational function field in the $2r-2$ independent coefficients of two polynomials $A,C$ of degrees at most $r-2$ over $\mathbb F_3$. Take all $3r-4$ roots of
$$
 P(T)=T^2 A(T)^3+C(T)^3
$$
in a splitting field. They are nonzero and simple since $C(0)\ne0$, $A,C$ are coprime (their resultant is generically nonzero), and $P'=-TA^3$. Take **any** $m$ roots as $X$, possible since $e\le r-3$. Use $P_X'$ above even when $X$ is a proper subset.

For $|B|=r$ put $w_i=A(i)/D_B(i)$ and $T_j=\sum_{i\in B}i^j w_i^3$. Then $T_0=0$ by interpolation of $A$ and cubing. Also $T_2=0$ by the root equation and interpolation of $C$. Set
$$
 g(B)=\left(\prod_{i\in B}i\right) T_1 .
$$
Since $(i-b)^2=i^2+ib+b^2$ in characteristic three, for $b\in B$ we get
$$
 b T_1=\sum_{i\in B}(i-b)^2 w_i^3
       =\sum_{i\in S}\frac{A(i)^3}{(i-b)D_S(i)^3}.
$$
Thus multiplying the last sum by $\prod_{i\in S}i$ gives $g(B)$. The simple poles cancel in $H_S$, leaving a zero at each point of $S$ and degree at most $2r-3=m-2-e$.

**Full support.** If $T_1=0$ for even one $B$, let $z_i^3=i$ in an algebraic closure. Taking cube roots gives
$$
 \sum_{i\in B} z_i^j w_i=0\qquad (j=0,1,2).
$$
These constraints have rank three by Vandermonde, including when $r=3$. The $z_i$ contribute transcendence degree at most $r$ over $\mathbb F_3$, and the $w_i$ at most $r-3$ more. Yet they determine both coefficient lists by interpolation from
$$
 A(i)=D_B(i)w_i,\qquad C(i)=-z_i^2D_B(i)w_i.
$$
This contradicts transcendence degree $2r-2$.

Finally the product of the $T_1$ over all $r$-subsets of the **entire** root set is symmetric in the roots and is a nonzero rational function of the coefficients. Clear denominators, excluding also zero leading coefficient, zero constant term and zero discriminant. These finitely many nonvanishing conditions hold simultaneously somewhere over the infinite field $\overline{\mathbb F}_3$. The specialized coefficients and all roots then lie in a common finite subfield. This proves Claim 1 without estimating its field size.

### 2. A kernel over the specified field

Allow infinity with column $(0,\ldots,0,1)$ and let $X$ be the finite parameters, so $|X|\ge m-1$. Set every coefficient on a row containing infinity equal to zero. Columns with infinity in $S$ are automatic. For infinity in $U$ its determinant on the remaining rows is $(-1)^r V(B)$, so the moment criterion still suffices. Invertible changes of coordinates and individual nonzero column scalings preserve nullity, since they only rescale matrix rows and columns.

Now take any $A\in\mathbb F_q[T]$ of degree at most $r-2-s$ and use the same $w_i,T_j$ as above. This time $T_0=T_1=0$, since $i^{3s}=i$ and both $A$ and $T^s A$ have degree at most $r-2$. Use
$$
 g(B)=T_2=\sum_{i\in S}\frac{A(i)^3}{(i-b)D_S(i)^3}.
$$
The first-order term at infinity vanishes because $\sum_{i\in S}A(i)/D_S(i)=0$ by $\deg A\le r-3$. Hence $\deg H_S\le2r-4$, enough even with infinity.

For nonzero $A$, $T_2$ cannot vanish on every finite $B$. It is the cube of the divided difference $\sum_{i\in B} i^{2s}A(i)/D_B(i)$. If all these vanish, the degree-at-most-$(r-2)$ interpolant on any fixed $r-1$ points agrees with $T^{2s}A(T)$ on all of $X$, by adding one point at a time. But
$$
 r-2 < 2s\le\deg(T^{2s}A)\le r-2+s<2r-2\le |X|,
$$
where $2r-1\le q+1$ and $r\ge s+2$. This contradicts the root bound. The map from $A$ to $\lambda$ is additive and scales by the cube of the scalar. Frobenius is bijective, so the images of a basis are independent, giving $r-1-s=k-s-2$ dimensions as claimed.

## Verification

Run `python3 attempts/mds-conjecture/code/ternary_chowdhury.py` from the root with assertions enabled. The [checker](code/ternary_chowdhury.py) uses exact arithmetic. These are consistency checks of the formulas, independent of the proofs above.

- At $q=9$ it checks all moments and all potentially nonzero matrix columns for $(k,e)=(5,1),(6,0),(6,1)$, with 60, 108 and 108 nonzero coefficients respectively. The first uses $P=T^8-1$, $A=T^2$, $C=-1$ and shows that arbitrary specialization need not preserve full support.
- With $A=1$ it checks all moments on 32 sets $S$ per instance (Python random seed 81) for $(q,k,e)=(27,12,6),(81,30,24),(81,30,25)$. The final instance includes infinity. These are 1,856 moment checks.
- For $(k,e,m)=(30,26,83)$ it takes $P=T^{83}-1$, $A=T^{27}$, $C=-1$ and the powers of a primitive 83rd root $z$. For $S=\{1,z,\ldots,z^{27}\}$ it checks 27 moments modulo $1+z+\cdots+z^{82}$ over $\mathbb F_3$. All 55 coefficients tested are nonzero in this quotient. This ring need not be a field. The calculation checks the identities simultaneously at all primitive roots, and a nonzero residue means nonvanishing at **some** root since the modulus is squarefree. It does not certify full support of this specialization.

No independent review or Lean proof is claimed. The attempt date is the claim date. Checks finished on December 12.

## Dead ends

The missing dimension in Fan's argument cannot be recovered by a uniform rank theorem, even if one only rules out full-support relations. At $q=81$, the pair $(k,e)=(30,26)$ in Claim 1 gives such relations on 83 points over a larger field. It also defeats the projected scalar vanishing step at the specific size 81. Indeed fix two points $D$ and project from their span. For a 27-set $J$ in the quotient take the functional induced by $\det(v,v_{D\cup J})$ and weight $\lambda_{D\cup J}$. Fan's Theorem 4.3 proof through the matching equations (before using $\rho\le e(p-2)$) gives a nonzero solution of his system (4.1) with $\rho=27$. Explicitly, on the complement of any 26-set $U$, complementing rows turns the relation into the kernel of inclusion from 28-sets to 29-sets on 57 points. Fan's Proposition 2.1(i) writes it as an inclusion image from 26-sets. Restricting to rows containing $D$ leaves a sum of indicators of avoiding fixed 26-sets. Each misses at least one of 27 disjoint pairs, so every signed matching sum vanishes.

For the actual field, Claim 2 prevents using a smaller universal test instead. It leaves open both a field-specific proof at length $q+2$ and a proof exploiting simultaneous compatibility across subarcs. A normal rational curve over $\mathbb F_q$ has only $q+1$ points. Neither claim produces a counterexample to Segre's conjecture.

## References

**Novelty check.** I searched for “MDS conjecture odd characteristic Fan”, “Chowdhury full row rank sharp normal rational curve” and “MDS conjecture characteristic three rank deficiency”. [Chowdhury](https://arxiv.org/pdf/1511.03623), Corollary 1.5 and the discussion after Theorem 1.8, already gives a computer example at $q=9,k=5,e=1$ and describes the degree-zero boundary. [Fan v2](https://arxiv.org/html/2610.03740v2), especially Proposition 2.1, Theorems 4.2–4.4, Corollary 4.5 and Lemma 5.1, gives the positive range. I found neither the all-degree full-support examples nor the fixed-field nullity bound in the sources checked. This is a sharpness result for a method. It does not enlarge the known range of MDS lengths.

Earlier attempts consulted in this directory:

- `2026-11-28-claude-opus-5-5-2026-preprints.md` and `2026-12-02-codex-open-codes.md` on the range and fixed frames.
- `2026-12-03-codex-wave-mds.md` and `2026-12-03-codex-attack-mds.md` on stabilizers and the failed rank threshold, extended here by explicit kernel constructions.
- `2026-12-05-claude-opus-5-5-q27-band-status.md` and `2026-12-08-claude-opus-5-5-bose-duality-lean.md` on the corrected small-field status and formal scope.
