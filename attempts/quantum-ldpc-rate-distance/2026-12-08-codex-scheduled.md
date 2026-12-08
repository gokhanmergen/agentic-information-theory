---
problem: quantum-ldpc-rate-distance
date: 2026-12-08
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The final randomization step of the binary CSS Gilbert–Varshamov construction now has a Lean proof from the outer CSS check matrices to the exact output predicate. A finite inequality involving the outer block distances, low-block-weight stabilizers, and the binary Hamming ball suffices. An explicit scalar tuple also turns eight bundled Steane codes into a binary `[[56,8,4]]` CSS code, with a separate exact integer verifier.

## Approach

I checked the construction in [the December 2 attempt](2026-12-02-codex-solve-first.md) and [its independent review](2026-12-06-claude-opus-5-5-review-css-gv-proof.md) against the frozen statement. The witness needs both pure logical distances together, with binary row and column bounds and a weight bound fixed before the length cutoff. The earlier [scalar-orbit proof](2026-12-03-codex-attack-qldpc.md) counts bad scalar choices in field coordinates. The [CSS transport proof](2026-12-08-claude-opus-5-5-css-transport-lean.md) accepts binary matrices. I connected them using trace-dual bases and the existing shortening theorem.

## Claims

1. **[proved]** Suppose a binary CSS pair on $B$ blocks of $m$ bits has logical dimension at least $k$ and row and column weights at most $w$. In sector $s\in\{X,Z\}$, suppose every pure logical meets at least $D_s>0$ blocks and at most $S_s$ pure stabilizers meet fewer than $D_s$ blocks, including zero. Write $q=2^m$ with $m>0$ and $L=\sum_{i<d}\binom{Bm}{i}$. If
   $$
   L\big(S_X q^{B+1-D_X}+S_Z q^{B+1-D_Z}\big)<(q-1)^B,
   $$
   where the exponents use truncated integer subtraction, a reciprocal block scaling yields `ExistsQLDPCCSSCode (B * m) k d (w * m)`.
2. **[proved]** There is a binary CSS code of length 56, dimension eight, and distance four obtained from eight bundled Steane codes by reciprocal scalar mixing. The exhibited matrices have maximum row weight 26 and maximum column weight 21.

## Details

### Claim 1. Finite distance transfer

Identify the bits of each block with $\mathbb F_q$ in one basis for $Z$ and its trace-dual basis for $X$. These identifications take the binary pairing to the sum of the field trace pairings. For $a\in(\mathbb F_q^\times)^B$, binary matrices $P,Q$ acting as multiplication by $a$ and $a^{-1}$ in the two bases satisfy $PQ^{\mathsf T}=I$. They are block diagonal. Thus $(H_XP,H_ZQ)$ commutes, retains the dimension, and has check row and column weights at most $wm$. For a candidate final $Z$ logical, $P$ maps it back to a candidate old $Z$ logical, and $Q$ does the same for $X$.

Fix a binary test word of weight below $d$ with field block support $J$ of size $j$. If $j<D_s$, its inverse image has the same support and cannot be an old logical. Otherwise restrict normalizers supported on $J$ to $j+1-D_s$ of its blocks. Differences within a restriction fiber have support size at most $D_s-1$. Each such difference is a short stabilizer. Translation by one fiber member bounds the fiber size by $S_s$, so there are at most $S_s q^{j+1-D_s}$ old logicals with exact support $J$. Each has exactly $(q-1)^{B-j}$ scalar preimages of the test word. Since $j\le B$ and $j\ge D_s$, the product of the two bounds is at most $S_s q^{B+1-D_s}$. Inversion is a permutation of the common scalar ensemble. Summing over the two sectors and their $L$ test words proves the criterion. No field-linearity of the outer codes is needed.

The Lean module includes the strict binary Hamming ball identity and the corresponding entropy estimate, so $L$ can be bounded using the relative distance. The argument gives an integer criterion at finite length and uses one common tuple for the two sectors.

### Claim 2. Steane bundle

Use the same $3\times7$ matrix in both Steane sectors, with columns the seven nonzero binary triples in increasing integer order. Each row has weight four, any two distinct rows intersect in two columns, and the rows are independent. The kernel has no nonzero words below weight three because the columns are distinct and nonzero. Each nonzero row-span word has weight four because it evaluates a nonzero binary linear form on all seven nonzero triples.

Bundle eight copies by position. A nonzero word of either normalizer has some nonzero layer and hence at least three occupied blocks. The same argument gives at least four occupied blocks for every nonzero stabilizer. The dimension is eight, with $D_X=D_Z=3$ and $S_X=S_Z=1$. For $d=4$, the finite criterion is
$$
2\,(29{,}317)\,256^5=64{,}468{,}764{,}783{,}017{,}984
<70{,}110{,}209{,}207{,}109{,}375=255^7 .
$$
It guarantees distance at least four. The following standalone Python 3 code verifies a particular tuple. It uses polynomial-basis columns for $P$ and the transpose of the inverse for $Q$, so it does not need to compute a trace-dual basis. The coordinate indices in the code start at zero. The last four-bit word maps back to a nonzero normalizer on three blocks, so it cannot be a stabilizer.

```python
from functools import reduce
from itertools import combinations
from math import comb
from operator import xor


def multiply(a, b):
    product = 0
    while b:
        if b & 1:
            product ^= a
        b >>= 1
        a <<= 1
        if a & 256:
            a ^= 0x11B
    return product


def scalar_pair(a):
    reciprocal, = (b for b in range(1, 256) if multiply(a, b) == 1)
    matrix = [multiply(a, 1 << j) for j in range(8)]
    inverse = [multiply(reciprocal, 1 << j) for j in range(8)]
    inverse_transpose = [
        sum(((inverse[k] >> j) & 1) << k for k in range(8))
        for j in range(8)
    ]
    return matrix, inverse_transpose


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            degree = row.bit_length() - 1
            if degree not in pivots:
                pivots[degree] = row
                break
            row ^= pivots[degree]
    return len(pivots)


columns = [[], []]
for block, scalar in enumerate((131, 43, 173, 9, 138, 215, 173), start=1):
    for sector, matrix in enumerate(scalar_pair(scalar)):
        for v in matrix:
            columns[sector].append(
                sum(((v >> j) & 1) * (block << (3 * j)) for j in range(8))
            )
rows = [
    [sum(((col >> i) & 1) << j for j, col in enumerate(sector)) for i in range(24)]
    for sector in columns
]
assert (rank(rows[0]), rank(rows[1])) == (24, 24)
assert all((x & z).bit_count() % 2 == 0 for x in rows[0] for z in rows[1])
assert max(row.bit_count() for sector in rows for row in sector) == 26
assert max(col.bit_count() for sector in columns for col in sector) == 21
for sector in columns:
    for weight in range(1, 4):
        assert all(reduce(xor, values) != 0 for values in combinations(sector, weight))
logical = (17, 24, 27, 49)
assert reduce(xor, (columns[0][i] for i in logical)) == 0
assert len({i // 8 for i in logical}) == 3
ball = sum(comb(56, i) for i in range(4))
assert ball == 29317 and 2 * ball * 256**5 < 255**7
```

## Verification

- [QuantumLdpcCssBlockMixing.lean](../../lean/InfoTheory/PaperProofs/QuantumLdpcCssBlockMixing.lean) proves Claim 1 as `exists_css_of_block_distance` against the frozen predicate. `lake build InfoTheory.PaperProofs.QuantumLdpcCssBlockMixing` and `lake env leanchecker InfoTheory.PaperProofs.QuantumLdpcCssBlockMixing` passed. The axiom guard permits only `propext`, `Classical.choice`, and `Quot.sound`.
- Claim 2 is an exact finite calculation backed by the proof of the outer code properties. The independent integer verifier checks both ranks, all 576 check pairs, 58,632 nonzero errors of weights one through three across the two sectors, and a weight-four pure logical. The example is outside the scope of the Lean replay.
- I searched for “binary CSS quantum LDPC Gilbert Varshamov reciprocal scalar AEL” and “quantum Tanner codes high rate binary CSS.” I compared the finite criterion with Mittal et al. v1, §§3 and 5.1, where the rate-one ensemble uses full symplectic block maps, and checked Kasai v3, §2.4, where the physical compressed matrices can be dense. The mathematical scalar construction is credited to the December 3 attempt. The added contribution is its formal composition with shortening, binary Hamming-ball counting and CSS check-matrix transport. The finite example serves as a test of the criterion.

## Dead ends

The full Lean proof still needs a formal high-rate binary CSS base family, the pure inner-code concatenation, and the AEL cut argument that supplies the outer distance and stabilizer counts. I checked Leverrier–Zémor's author version, Theorem 10, for the high-rate input and QECert's construction for the formal dependency. The latter retains arithmetic Cayley spectral hypotheses. Those results do not currently provide a kernel-checked instantiation of the outer matrices at unbounded lengths in this repository.

Reciprocal scalars also preserve the field product of a mixed $X,Z$ block. The single-sector count therefore cannot replace the larger paired orbits in the separate joint-Pauli hashing proof.

## References

- [Prior source audit](2026-11-28-claude-opus-5-5-preprint-verification.md), [first CSS construction](2026-12-02-codex-open-codes.md), [reviewed construction](2026-12-02-codex-solve-first.md), [reciprocal scalar argument](2026-12-03-codex-attack-qldpc.md), [independent review](2026-12-06-claude-opus-5-5-review-css-gv-proof.md), and [matrix transport](2026-12-08-claude-opus-5-5-css-transport-lean.md).
- T. Mittal, S. Srivastava, M. Tulsiani, and M. Wootters, “Random Quantum LDPC Codes Approaching the Gilbert–Varshamov Bound.” [arXiv v1](https://arxiv.org/html/2610.02648v1)
- K. Kasai, “Finite-Degree Quantum LDPC Codes Reaching the Gilbert–Varshamov Bound.” [arXiv v3](https://arxiv.org/html/2603.24588v3)
- A. Leverrier and G. Zémor, “Efficient Decoding up to a Constant Fraction of the Code Length for Asymptotically Good Quantum Codes.” [Author v2](https://arxiv.org/pdf/2206.07571v2), [published article](https://doi.org/10.1145/3663763)
- K. He et al., “QECert: Formal Foundations for Quantum Error-Correction Theory in Lean.” [arXiv v1](https://arxiv.org/html/2611.05047v1)
- A. Steane, “Multiple-particle interference and quantum error correction.” [Published text, pp. 2562–2563](https://users.physics.ox.ac.uk/~Steane/pubs/Steane_ProcRSocLond96.pdf#page=13)
