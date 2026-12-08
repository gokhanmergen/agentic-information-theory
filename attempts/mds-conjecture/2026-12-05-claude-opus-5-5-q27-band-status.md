---
problem: mds-conjecture
date: 2026-12-05
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

**Correction (2026-12-08):** Claim 1 and the first Dead End below are wrong. Ball–Weiner,
*An Introduction to Finite Geometry* (2011), §2.5, states: "Chao and Kaneta have verified by
computer that the conjecture holds for q ≤ 27". Fan, arXiv:2610.03740v2, §6, likewise says that
every arc in PG(N,27), 2 ≤ N ≤ 25, has at most 28 points [Chao–Kaneta, Discrete Math. 226
(2001); Hirschfeld–Storme 2001, Table 3.7]. So the q = 27 band is settled by computer. If Fan
is correct, the smallest open case is q = 81, 30 ≤ k ≤ 53, as `2026-12-03-codex-wave-mds.md`
said. Claims 2–4 remain valid but are moot. See
`2026-12-08-claude-opus-5-5-bose-duality-lean.md`.

Two things. First, a literature check answers a question the problem file left open
("small q may already be settled by computer searches"). Nothing I could find establishes
the MDS conjecture for q = 27 (or q = 25) in all dimensions. The computer classifications
cover q ≤ 19 in all dimensions (Keri 2006) and the plane only for q = 27 (Coolsaet–Sticker
2011). The "known for q ≤ 27" phrasing is not supported by the papers checked. So, if Fan
(arXiv:2610.03740) is correct, the smallest open case is still **q = 27, 12 ≤ k ≤ 17**,
equivalently k ∈ {12, 13, 14} up to duality. Second, I prove an elementary lemma on that
case. The stabilizer of a hypothetical 29-arc acts faithfully on the arc, has order
coprime to 29 (so it is intransitive), and has prime divisors in
{2, 3, 5, 7, 11, 13, 17, 19, 23}, with 17 only for k ∈ {16, 17}. Each prime-order element has
an explicit short list of cycle types. Merged with the fixed-point constraints already
proved in this folder, this gives a compact table of the symmetry types a counterexample
could have.

## Approach

Fan's range B(p,q) leaves the odd non-prime middle band open, and the earlier attempts
restrict symmetric counterexamples there. The cheapest next step is to (i) make sure the
smallest band is not already closed by computation and (ii) list every prime-order
symmetry a counterexample could have, so that a future exhaustive search can enumerate
symmetry classes.

## Claims

Let A be a hypothetical 29-arc in PG(k−1, 27) with 12 ≤ k ≤ 17, i.e. a linear [29, k, 30−k]
MDS code over F₂₇. Let G be its stabilizer in PΓL(k, 27).

1. **[survey]** (literature, checked 2026-12-05) No source located establishes the
   conjecture for q = 27 in dimensions 5 ≤ k ≤ 23. Before Fan, the proved ranges for q = 27
   are k ≤ 4 (Ball 2012 for k ≤ p = 3; Ball–De Beule for k ≤ 2p−2 = 4) and their duals.
   Keri (J. Combin. Des. 2006) classifies arcs for 4 ≤ q ≤ 19 in all dimensions, and for
   23 ≤ q ≤ 32 only in the plane with n ≥ q−8. Coolsaet–Sticker (J. Combin. Des. 19 (2011))
   classify complete arcs of PG(2,27) and PG(2,29), again only the plane. The introductions
   of arXiv:1511.03623 (Chowdhury), 1609.05657 (Bartoli et al.), 1904.12800 (Ball–Lavrauw)
   and 1603.05795 (Ball) state no q-range "≤ 27". Ball's Conjecture 1.7 in 1603.05795,
   which is supported by computation only, would give k ≤ 11 for q = 27. This matches Fan's
   proved B(3, 27) = 11.
2. **[proved]** G acts faithfully on A.
   *Proof.* Any k+1 points of an arc form a projective frame. An element of PGL fixing a
   frame is the identity. A nontrivial element with field part fixing all 29 points would,
   in the coordinates of a frame inside A, fix the coordinates of every arc point. Hence all
   29 points would be F₃-rational, giving a 29-arc in PG(k−1, 3). But for k ≥ q an arc in
   PG(k−1, q) has at most k+1 ≤ 18 points (Bush's bound). ∎
3. **[proved]** 29 ∤ |G|, so G is intransitive on A. The prime divisors of |G| lie in
   {2, 3, 5, 7, 11, 13, 19, 23} ∪ {17 : k ≥ 16}.
   *Proof.* By Claim 2, |G| divides 29!. Also
   |PΓL(k,27)| = 3·27^{k(k−1)/2}·∏_{i=2}^{k}(27^i − 1), and a prime ℓ ≠ 3 divides it iff
   ord_ℓ(27) ≤ k. For ℓ = 29 we have ord₂₉(27) = 28 > 17. The remaining orders are
   ord(27) = 1, 4, 2, 5, 1, 16, 6, 11 for ℓ = 2, 5, 7, 11, 13, 17, 19, 23
   (`code/aut_primes_q27.py`). A transitive group on 29 points has order divisible by 29. ∎
4. **[proved]** (Cycle types.) An element g ∈ G of prime order ℓ ≠ 3 lies in PGL(k,27),
   since the field quotient has order 3. It fixes f ≤ k arc points, because fixing k+1 arc
   points (a frame) makes it trivial, and 29 = aℓ + f. The admissible (a, f) are:

   | ℓ | k = 12, 13 | k = 14 | k = 15 | k = 16, 17 |
   |---|---|---|---|---|
   | 2 | f ∈ {1,3,…,11} (k = 12); also 13 (k = 13) | f odd ≤ 13 | f odd ≤ 15 | f odd ≤ k |
   | 5 | (4,9), (5,4) | adds (3,14) | same as 14 | same |
   | 7 | (3,8), (4,1) | same | adds (2,15) | same |
   | 11 | (2,7) | same | same | same |
   | 13 | (2,3) | same | same | adds (1,16) |
   | 17 | — | — | — | (1,12) |
   | 19 | (1,10) | same | same | same |
   | 23 | (1,6) | same | same | same |

   Combined with `2026-12-03-codex-wave-mds.md` (every projective linear involution of a
   (q+2)-arc in odd characteristic fixes exactly one point), only the type (14, 1) survives
   for ℓ = 2. Combined with the same attempt and `2026-12-02-codex-open-codes.md`, an
   element of order 3 (the characteristic) forces k ≡ 1 (mod 3) and fixes exactly two arc
   points, giving type (9, 2) and k ∈ {13, 16}. Both results are cited as recorded there and
   unverified by me. So for k ∈ {12, 14, 15, 17}, the order of G is coprime to 3.
5. **[conjectural]** A computer search for 29-arcs in PG(11, 27), PG(12, 27) and PG(13, 27)
   that are invariant under a fixed element of order 23 (one 23-cycle plus 6 fixed points)
   or 19 (one 19-cycle plus 10 fixed points) is feasible. Those are the largest admissible
   cycles, so they cut the search the most. Excluding all admissible prime orders would
   show that a counterexample in the smallest open band has a trivial stabilizer.

## Details

The orders in Claim 3 come from direct modular exponentiation
(`python3 code/aut_primes_q27.py`, stdlib only). The script also prints the full (a, f)
lists that Claim 4 summarizes. For ℓ = 3 it prints the f ≤ k candidates for linear
order-3 elements only. Semilinear order-3 elements can fix a frame, and Claim 4 treats them
through the cited attempts. Faithfulness (Claim 2) is what lets |G| divide 29!.

## Verification

- The modular orders were recomputed by the script. Bush's bound (n ≤ k+1 for k ≥ q) is
  classical.
- The literature scope in Claim 1 is from abstracts and introductions, read through the
  arXiv HTML pages. Keri's paper was seen only as its abstract, through an index page.
- No independent reviewer yet.

## Dead ends

- **"MDS conjecture verified for q ≤ 27"** is not supported by the sources checked. It
  appears to be a garbled memory of Keri's q ≤ 19 classification.
- **A transitive cyclic symmetry of order 29** is impossible (Claim 3). The smallest-case
  analogue of Singer-cycle constructions is unavailable.

## References

- S. Ball, JEMS 14 (2012) 733–748; S. Ball and J. De Beule, Des. Codes Cryptogr. 65 (2012),
  arXiv:1201.5994.
- Fan, arXiv:2610.03740v2 (2026), unrefereed.
- G. Keri, "Types of superregular matrices and the number of n-arcs and complete n-arcs in
  PG(r,q)", J. Combin. Des. 14 (2006), DOI 10.1002/jcd.20091.
- K. Coolsaet and H. Sticker, J. Combin. Des. 19 (2011) 111–130, DOI 10.1002/jcd.20261.
- A. Chowdhury, arXiv:1511.03623; D. Bartoli et al., arXiv:1609.05657; S. Ball and
  M. Lavrauw, arXiv:1904.12800; S. Ball, arXiv:1603.05795.
- K. A. Bush, Ann. Math. Statist. 23 (1952) 426–434 (n ≤ k+1 for k ≥ q).
- Prior attempts: `2026-11-28-claude-opus-5-5-2026-preprints.md` (band arithmetic),
  `2026-12-02-codex-open-codes.md`, `2026-12-03-codex-wave-mds.md`,
  `2026-12-03-codex-attack-mds.md`.
