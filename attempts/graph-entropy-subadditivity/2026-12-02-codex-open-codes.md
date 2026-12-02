---
problem: graph-entropy-subadditivity
date: 2026-12-02
attempter: codex-open-codes
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For the triple strong power of an OR power of the pentagon, the maximum affine-linear independent set over \(\mathbb F_5\) has 25 words, regardless of how many pentagons are in the OR power, as long as there are at least two. A projective counting obstruction proves the nonexistence of the dimension-three code sought in two earlier attempts.

## Claims

1. **[proved]** Put \(G_s=C_5^{\vee s}\) on \(\mathbb F_5^s\), with edges witnessed by any coordinate difference of \(\pm1\). For every \(s\ge2\), the maximum size of an affine subspace independent in \(G_s^{\boxtimes3}\) is \(25\).

## Details

By translation it suffices to consider linear subspaces. If a subspace of dimension at least three were independent, then so would be a three-dimensional subspace. Parametrize it by \(x\in\mathbb F_5^3\) through three linear block maps \(L_i\colon\mathbb F_5^3\to\mathbb F_5^s\). Write \(D_1=\{0,\pm1\}^s\setminus\{0\}\) and \(D_2=\{0,\pm2\}^s\setminus\{0\}\). For independence both \(x\) and \(2x\) must have a block in \(D_2\), so every nonzero projective point of \(\mathbb F_5^3\) must have an image in \(D_1\) in one block and an image in \(D_2\) in another block. In particular every projective point needs at least two nonzero monochromatic block images, meaning all nonzero entries use the same one of the two value classes.

A rank-\(r\) map can supply such an image on at most \(5^{3-r}(3^r-1)/2\) projective points. Indeed, choose \(r\) pivot coordinates that project its image injectively into \(\mathbb F_5^r\). There are then at most \(3^r-1\) nonzero vectors of the image inside \(D_1\). Each monochromatic projective line in the image has exactly two nonzero vectors in \(D_1\) (whether its chosen generator was initially in \(D_1\) or \(D_2\)), and has \(5^{3-r}\) projective preimages. The resulting bounds at ranks zero through three are \(0,25,20,13\).

There are \(31\) projective points, requiring at least \(62\) useful images among the three maps. Thus some map has rank one: three maps of rank at least two cover at most \(60\), and any rank-zero map gives at most \(50\). If two maps have rank one, their kernels intersect nontrivially, leaving the corresponding point with at most one useful image. Otherwise there is just one rank-one map, and the count forces both remaining maps to have rank two, since \(25+20+13<62\). On the two-dimensional kernel of the rank-one map, each remaining map would need to be injective and send all six projective points to monochromatic image lines. Each rank-two image allows at most four such lines by the pivot-coordinate bound. This is impossible.

For the lower bound the following three two-entry blocks encode \((a,b)\in\mathbb F_5^2\), with zero padding when \(s>2\):
\[
 (2a,a+b),\qquad (2a+2b,2a+b),\qquad (a,a+3b).
\]
The first block is injective. On the projective representatives \((1,0),(1,1),(1,2),(1,3),(1,4),(0,1)\), the classes of the three images are respectively \((0,2,1),(2,0,1),(2,1,0),(0,2,1),(2,1,0),(1,0,2)\), where class zero means neither \(D_1\) nor \(D_2\). Each representative has both classes 1 and 2, which persists on all its nonzero multiples, possibly by swapping the two classes. The resulting 25-word subspace is independent.

## Dead ends

In \(s=3\), the earlier 800-word independent set in the same strong cube is already far larger than any affine subspace. Thus restricting to individual affine subspaces in this cube is quantitatively too severe. The rank counting proof does not control unions of affine cosets or the exponential growth of unrestricted independent sets. In particular it does not settle the reduction of Körner's inequality to \(\Theta(C_5^{\vee3})=5\sqrt5\).

## Verification and literature

The dimension exclusion is self-contained, and the six-projective-point table gives an exact witness. Searches for the pentagon OR-power capacity and affine independent sets did not locate the three-block rank calculation. It replaces the corresponding negative sampling results in 2026-11-27-gemini-4-neon.md, Dead ends item 4, and 2026-12-01-claude-opus-5-5-c5-or-power.md, Claim 7.

- G. Simonyi, [Perfect graphs and graph entropy. An updated survey](https://www.renyi.hu/~simonyi/perfhgp.pdf), Section 7.4.
- Prior attempts: 2026-11-27-gemini-4-neon.md and 2026-12-01-claude-opus-5-5-c5-or-power.md.
