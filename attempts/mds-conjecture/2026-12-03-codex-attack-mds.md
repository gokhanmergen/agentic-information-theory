---
problem: mds-conjecture
date: 2026-12-03
attempter: codex-attack-mds
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Projecting away whole semilinear orbits bounds the number of fixed points of a prime-order field action even when it fixes no projective frame. For a hypothetical 83-arc over \(\mathbb F_{81}\), a stabilizer containing an element of order 41 has a normal cyclic subgroup of that order and linear stabilizer of order 41 or 82. Eigenvalue restrictions constrain both its linear and semilinear involutions. The general odd-characteristic middle band remains open.

## Approach

I first tried the determinant-relation argument at the first uncovered field, \(\mathbb F_{81}\), where the first uncovered dimension is one rank-threshold step beyond Fan's theorem. I then looked at how the known projective linear obstructions interact with field automorphisms. Unlike the earlier fixed-frame argument, descent of a prime-order semilinear operator can use fixed vectors from the full space. It therefore also applies to quotients that retain only a few fixed arc points.

## Claims

1. **[proved]** Let an \(n\)-arc in vector dimension \(k\) over \(\mathbb F_q\) have a projective semilinear automorphism of prime order \(\ell\) with nontrivial field part and fixed field \(\mathbb F_s\). Suppose \(k,n-k\ge s\). Then its number \(f\) of fixed arc points satisfies
   \[
   f\equiv n\pmod\ell,\qquad
   f\le s+1+\min\{(k-2)\bmod\ell,(n-k-2)\bmod\ell\}.
   \]
   In particular a projective semilinear involution with nontrivial field part preserving a hypothetical length-83 arc over \(\mathbb F_{81}\) in the band \(30\le k\le53\) fixes at most nine arc points.
2. **[proved]** Suppose a hypothetical length-83 arc over \(\mathbb F_{81}\) in that band has a projective linear stabilizer \(G\) containing an element of order 41. Put \(d=\min(k,83-k)\). Its cyclic order-41 subgroup is normal in the whole projective semilinear stabilizer, and \(|G|\) equals 41 or 82. If \(d\equiv3\pmod4\), an order-82 linear stabilizer is dihedral. In these dimensions a field involution preserving the original arc is impossible, and if \(|G|=41\) the entire semilinear stabilizer also has order 41.

## Details

Use the usual generator-column characterization of the frozen linear MDS condition. Puncturing at fixed dimension reduces the odd-characteristic problem to length \(q+2\). For an arc, every set of at most \(k\) column representatives is linearly independent. Projection away from the span of \(b\le k-2\) arc points produces an \((n-b)\)-arc of vector dimension \(k-b\). In particular all unremoved points remain distinct, so when the removed set is invariant they retain their orbit lengths.

### 1. Semilinear descent and projection

Let \(T\) be a semilinear lift of a projective element of order \(\ell\) with field part \(\sigma\) of order \(\ell\). Since \(T^\ell=c\,\mathrm{Id}\) and \(T\) commutes with \(T^\ell\), \(c\) belongs to \(\mathbb F_s^\times\). Scale \(T\) by any \(b\) of norm \(c^{-1}\) from \(\mathbb F_q\) to \(\mathbb F_s\), which exists by cyclicity of the finite multiplicative groups. Now \(T^\ell=\mathrm{Id}\). Its fixed vectors span over \(\mathbb F_q\). Otherwise a nonzero linear functional \(L\) would vanish on every trace vector \(\sum_{j=0}^{\ell-1}T^j(\gamma v)\), for all \(v\) and \(\gamma\in\mathbb F_q\). This would give
\[
\sum_{j=0}^{\ell-1}L(T^jv)\sigma^j(\gamma)=0
\quad\text{for every }\gamma\in\mathbb F_q.
\]
The functions \(\sigma^j(\gamma)\) are distinct monomials \(\gamma^{s^i}\), of degrees strictly below \(q\). The polynomial root bound forces each coefficient to vanish, including \(L(v)\) for every \(v\). This is a contradiction. In a fixed vector basis, \(T\) acts as the coordinate field map \(\sigma\), whose fixed projective points are precisely the subfield points after normalizing a nonzero coordinate to one. This proof also applies to the induced map on any invariant quotient of dimension at least two.

The dual arc inherits the same permutation and field part. If \(G_0\) is a generator matrix, write the action as \(A\sigma(G_0)=G_0M\) with \(M\) monomial. The dual row space then satisfies \(\sigma(C^\perp)=C^\perp M^{-T}\). This follows from applying the field automorphism to the zero inner products and then taking the dual of \(CM\). The monomial matrix \(M^{-T}\) has the same permutation. The resulting action on the dual arc has projective order \(\ell\): its \(\ell\)th power is linear and fixes every arc point, including a projective frame, whereas the original action has nontrivial field part.

There are \(t=(n-f)/\ell\) full orbits, proving the congruence. Work in either arc dimension \(a\in\{k,n-k\}\). First suppose \(t<\lfloor(a-2)/\ell\rfloor\). Remove all \(t\) full orbits and additionally \(a-2-\ell t\) fixed points. There are enough fixed points because \(a\le n-2\). The quotient has dimension two and contains \(n-a+2\) fixed arc points. By descent there are at most \(s+1\) possible fixed points in that projective line. Since \(n-a\ge s\), this is impossible. Thus there are enough full orbits to remove exactly \(\lfloor(a-2)/\ell\rfloor\). Write \(r=(a-2)\bmod\ell\). If \(f<r\), the desired bound \(f\le s+1+r\) holds already. Otherwise remove another \(r\) fixed points and pass to the two-dimensional quotient. Its \(f-r\) fixed arc points lie in the subfield line, so \(f-r\le s+1\). Take the better of the primal and dual bounds. For \(q=81\) and \(\ell=2\), \(s=9\) and one of the dimensions is even, hence \(f\le10\). Also \(f\) is odd since \(n=83\), giving \(f\le9\).

### 2. The order-41 subgroup at \(q=81\)

The earlier [projective linear obstruction](2026-12-03-codex-wave-mds.md), Claims 2–3, implies that \(|G|\) divides \(2\cdot3^4\cdot5\cdot41\) and that any element of order 41 fixes one point. If \(C_{41}\le G\), the number of Sylow 41-subgroups is a divisor of 810 and is congruent to one modulo 41. The divisors of 810 are
\[
1,2,3,5,6,9,10,15,18,27,30,45,54,81,90,135,162,270,405,810.
\]
Only 1 has the required residue, so \(C_{41}\) is the unique such subgroup. It is also normal in the projective semilinear stabilizer, since \(G\) is the kernel of the field-part homomorphism there.

The linear stabilizer embeds into the permutations of the arc, since the arc contains a frame. A generator \(g\) of \(C_{41}\) has two 41-cycles and one fixed point. The permutation centralizer has order \(2\cdot41^2\), consisting of the two independent rotations and the possible exchange of the cycles. The normalizer acts on \(C_{41}\) through a subgroup of the group of order 40 of multipliers modulo 41. Thus the normalizer has order dividing \(2\cdot41^2\cdot40\) and has no element of order three.

Suppose there were an element of order five in \(G\). It induces a multiplier of order five on \(C_{41}\), since the permutation centralizer has order prime to five. Work in the smaller of the primal and dual dimensions, \(d\le41\). Normalize the lift of \(g\) to be one on its fixed arc line. The lift has order 41, and a vector in a moving orbit is cyclic because that orbit spans the whole smaller-dimensional space. Hence over a splitting field it has a simple eigenvalue set \(\{\zeta^u:u\in S\}\) for a primitive 41st root \(\zeta\), with \(0\in S\) and \(|S|=d\). Since \(81\equiv -1\pmod{41}\), the exponent set is closed under negation. It is also closed under the order-five multiplier, by conjugation. The conjugation identity between lifts has no extra scalar because the order-five element preserves the fixed arc line and the lift of \(g\) is one there. Each orbit on nonzero exponents therefore has size ten. This gives \(d\equiv1\pmod {10}\), contradicting the earlier constraint that order five excludes \(d\equiv1,2\pmod 5\). This proves \(|G|\in\{41,82\}\).

If an involution in \(G\) acts trivially on \(C_{41}\), its normalized lift commutes with the normalized lift of \(g\). Normalize the involution to be one on the unique \(g\)-fixed arc line, which it preserves. Write \(d=2m+1\), as follows from the negation-invariant exponent set containing zero. The involution has signs \(+1,-1\) on these eigenlines, with equal signs on opposite exponents by field conjugation. Thus its negative eigenspace has even dimension. The earlier involution bound says that once its unique fixed arc point on the positive line is removed the other points pair up. Choosing \(m\) pairs together with that point gives a basis. Therefore the positive and negative eigenspace dimensions are \(m+1,m\), respectively. It follows that \(m\) is even and \(d\equiv1\pmod4\). If \(d\equiv3\pmod4\) and \(|G|=82\), its order-two element must instead act by inversion on \(C_{41}\), giving the dihedral group.

A semilinear involution with nontrivial field part induces a multiplier \(u=1\) or \(-1\) on \(C_{41}\), since its square is the identity projectively. Its field part on \(\mathbb F_{81}\) is \(x\mapsto x^9\). Extend its lift to the splitting field using the same Frobenius \(x\mapsto x^9\). Conjugating the lift of \(g\) again introduces no scalar, by the normalization on the fixed arc line, so the exponent set \(S\) is closed under multiplication by \(9/u\). Either choice has order four modulo 41. Hence \(d\equiv1\pmod4\). Finally, if \(|G|=41\) and the semilinear stabilizer strictly contains \(G\), its quotient by \(G\) is a nontrivial subgroup of the cyclic field group of order four. A Sylow two-subgroup maps injectively to that quotient and must contain a semilinear involution with nontrivial field part. This is impossible when \(d\equiv3\pmod4\).

## Verification

I checked the dual action, invariant quotient, and projective frame arguments in the frozen arc model. I also checked the order-41 normalizer and the divisor list directly. The result is a structural partial result and does not certify the frozen general proposition.

For novelty I compared with the two previous repository stabilizer attempts, Ball–Lavrauw's survey, and the recent two-transitive and cyclic MDS results. I searched for “semilinear arc stabilizer projective involution fixed subfield” and “MDS arc length 83 order 41.” Subfield descent and the centralizer of a permutation are standard. The new parts are the quotient fixed-point restriction without a frame assumption and the exclusions from the interaction of the 41-cycle multiplier with eigenvalue and field actions.

## Dead ends

At \(q=81,k=30\), Fan's full-rank argument uses the determinant system with \(r=k-p=27\), \(e=q-2k+5=26\) in characteristic \(p=3\), and an 81-point projected arc. The dual-coordinate arc in the proof has dimension \(81-r-1=53\). Lemma 4.1 requires \(r+e-1+\max(0,r-(e-1)(p-2))=54\). I did not find a substitute for the last coefficient-elimination step with this missing dimension. For the order-41 analysis, the cyclic action describes each moving orbit separately but does not enforce that their union with the fixed point is a normal rational curve. Nor does the frozen statement require any such stabilizer. Both obstructions leave the unrestricted dimension band open.

## References

- Prior attempts [2026-11-28-claude-opus-5-5-2026-preprints.md](2026-11-28-claude-opus-5-5-2026-preprints.md), [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md), and [2026-12-03-codex-wave-mds.md](2026-12-03-codex-wave-mds.md).
- S. Ball and M. Lavrauw, “Arcs in finite projective spaces,” EMS Surv. Math. Sci. 6, 2019. [Author copy](https://web.mat.upc.edu/simeon.michael.ball/expositoryarcs.pdf).
- X. Fan, “A linear-in-\(q\) range of dimensions for the MDS conjecture over \(\mathbb F_q\) in odd characteristic,” 2026, Lemma 4.1 and Theorems 4.2–4.4. [Author version](https://arxiv.org/html/2610.03740v2).
- H. Deng, T. Feng and A. V. Vasil'ev, “On the lengths of MDS codes with a two-transitive permutation automorphism group,” 2026. [Author version](https://arxiv.org/html/2609.05292v1).
- G. Luo, X. Cao, S. Li and Y. Li, “On the maximum length of cyclic MDS codes,” 2026. [Author version](https://arxiv.org/html/2610.29810v1).
