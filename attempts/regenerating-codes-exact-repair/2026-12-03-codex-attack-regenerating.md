---
problem: regenerating-codes-exact-repair
date: 2026-12-03
attempter: codex-attack-regenerating
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For every number of nodes $n\ge 8$, the exact-repair and original-variable Shannon regions coincide on the segment adjacent to minimum repair bandwidth for $(n,4,7)$. The converse follows from 49 exact rational Shannon inequalities. This settles one of the two missing interior facets in the first open $k=4$ instance of the earlier tradeoff conjecture.

## Approach

I first tested the distinction in the frozen statement between actual codes and arbitrary polymatroids. For $d=k$, the natural place to look is $(8,7,7)$, where Tian's conditional-copy converse gives the exact achievable region and leaves open whether the same bounds follow from original-variable Shannon inequalities. The conditional sampled joint law requires extra variables. Shannon monotonicity and submodularity on the original variables do not supply that construction directly. The previous repository attempt's restricted-LP optima also cannot serve as feasible points of the unrestricted Shannon outer region. I then looked for a new original-variable converse for four-node reconstruction, starting with the first missing helper count in the two earlier exact characterizations.

## Claims

1. **[proved]** For every $n\ge8$, the original-variable Shannon region in the frozen statement for $(n,4,7)$ satisfies
   $$28\bar\alpha+134\bar\beta\ge15.$$
2. **[proved]** For $n\ge8$ and $27/104\le\bar\alpha\le 7/22$, the minimum $\bar\beta$ in the exact-repair region and in the Shannon outer region is $(15-28\bar\alpha)/134$. All pairs with the same $\bar\alpha$ and larger $\bar\beta$ also lie in both regions.

## Details

### 1. Converse

Fix eight nodes of a witnessing polymatroid. Keep the eight storage symbols $W_i$ and, for each $i$, the symbols $S_{j\to i}$ for the repair using the other seven selected nodes. Pull back the set function along these 64 labels. This preserves the polymatroid axioms even if two labels denote the same underlying variable. Four selected storage nodes already have joint rank one. The selected eight storage nodes have joint rank at most one by monotonicity and at least one by reconstruction. All chosen repair messages are determined by those storage nodes, so the rank of the full labelled ground set $V$ is also one.

Average the restricted function over all permutations of the eight nodes, including their induced permutations on the helper messages, to obtain $h$. This preserves all constraints and the two singleton upper bounds. With $\operatorname{cl}(X)$ denoting the result of adjoining outgoing messages of present storage nodes, storage nodes whose full repair input is present, and all of $V$ when four storage nodes are present, we have $h(X)=h(\operatorname{cl}(X))$. Indeed if adjoining a variable to its determining set costs zero, submodularity and monotonicity give zero cost when adjoining it to any superset of that determining set.

The certificate in Verification is a nonnegative sum of elemental submodularity inequalities
$$h(X+a)+h(X+b)-h(X+a+b)-h(X)\ge0$$
and monotonicity inequalities $h(Y)-h(X)\ge0$ for $X\subseteq Y$. Apply the closure identity and permutation invariance to collect the coefficients. After dropping the zero coordinate $h(\varnothing)$, the weighted sum equals
$$28h(\{W_0\})+134h(\{S_{0\to1}\})-15h(V).$$
The singleton bounds and $h(V)=1$ prove Claim 1.

For scale, the point $(3/10,49/1000)$ meets the functional cut-set bound, since the four terms sum to $207/200$, and meets every conditional-copy inequality in [the earlier attempt](2026-12-03-codex-wave-regenerating.md). To check the latter, multiply each slack by $1000$ before normalization by the coefficient of the file size. At $q=1,2,3,4$ it is, respectively,
$$396\binom r2-100r+196,\quad592\binom r2-400r+441,\quad
788\binom r2-700r+735,\quad984\binom r2-1000r+1078.$$
The first three are positive and increasing for integers $r\ge1$. The fourth has its minimum at $r=2$, where it is 62. Claim 1 excludes the pair because its left-hand side is $7483/500<15$.

### 2. Attainment

Elyasi and Mohajer's Theorem 1, equation (3), gives the unnormalized storage, per-helper bandwidth, and file size triples $(7,1,22)$ and $(27,6,104)$ at Cascade modes 1 and 2, respectively. It applies to every $n\ge8$. For the frozen model, enumerate the field-vector alphabets of these finite linear codes. Their logarithmic alphabet ratios equal the corresponding ratios of symbol counts. Both normalized pairs saturate Claim 1. Independent concatenation of integer numbers of the two codes over a common field yields weights $22u/(22u+104v)$ for nonnegative integers $u,v$ with $u+v>0$. These weights are dense in $[0,1]$, so the closure in the exact-repair definition contains the full segment. Both budget coordinates are upper bounds, which gives the claim for larger bandwidths as well.

Here the inclusion of the exact-repair closure in the Shannon region uses compactness on a fixed labelled ground set, for any admissible $(n,k,d)$. Use labels for storage and all valid helper triples, with one common label set for all codes in the sequence. Give each finite file the uniform law and divide the entropies by the logarithm of its size. Reconstruction and determinacy ensure that the full entropy is one and all coordinates belong to $[0,1]$. A convergent subsequence preserves every polymatroid inequality, reconstruction equality, repair constraint, and singleton upper bound. This gives the inclusion for the actual model with helper-set-dependent messages.

## Verification

The following standalone certificate uses the existing verifier, which computes canonical representatives by enumerating permutations independently of the C++ LP generator. Each monotonicity row is checked for set inclusion and each coefficient for positivity. Only exact rational arithmetic is used to check all orbit coefficients. Execute the following block from the repository root.

```python
import sys

sys.path.insert(0, "attempts/regenerating-codes-exact-repair/code/n56")
from verify_n56 import ExactShannonVerifier

submodularity = [
    (882, 0x0000000000000000, 0, 16),
    (20, 0x8000000000000000, 0, 20),
    (58, 0x8000000000000000, 6, 7),
    (20, 0x4080000000000000, 5, 6),
    (342, 0x0000000000007f01, 1, 24),
    (430, 0x0000000000007f01, 16, 31),
    (360, 0x8000000000007f01, 20, 27),
    (270, 0x4080000000007f01, 19, 26),
    (180, 0x2040800000007f01, 18, 25),
    (90, 0x1020408000007f01, 17, 24),
    (58, 0x0200000000007f01, 1, 28),
    (20, 0x0204000000007f01, 1, 56),
    (52, 0x0300000000007f01, 1, 28),
    (6, 0x0300000000007f01, 6, 7),
    (52, 0x0302000000007f01, 5, 7),
    (20, 0x8204000000007f01, 6, 7),
    (52, 0x00000000003fff03, 2, 32),
    (232, 0x00000000003fff03, 24, 39),
    (174, 0x80000000003fff03, 27, 34),
    (116, 0x40800000003fff03, 26, 33),
    (58, 0x20408000003fff03, 25, 32),
    (52, 0x04000000003fff03, 2, 35),
    (18, 0x04000000003fff03, 7, 23),
    (78, 0x05000000003fff03, 2, 35),
    (20, 0x05000000003fff03, 7, 51),
    (26, 0x05020000003fff03, 2, 35),
    (26, 0x05020400003fff03, 2, 35),
    (26, 0x05020408003fff03, 3, 28),
    (20, 0x06000000003fff03, 2, 35),
    (15, 0x07000000003fff03, 2, 35),
    (5, 0x07000000003fff03, 6, 7),
    (10, 0x07020000003fff03, 2, 35),
    (5, 0x07020000003fff03, 5, 7),
    (5, 0x07020400003fff03, 2, 35),
    (5, 0x07020400003fff03, 4, 7),
    (5, 0x07020408003fff03, 3, 28),
    (5, 0x000000001fffff07, 29, 30),
    (39, 0x000000001fffff07, 32, 47),
    (26, 0x800000001fffff07, 34, 41),
    (13, 0x408000001fffff07, 33, 40),
    (26, 0x090000001fffff07, 35, 42),
]
monotonicity = [
    (90, 0x04080000003fff03, 0x0408000000bfff03),
    (90, 0x04081000003fff03, 0x0408100000bfff03),
    (90, 0x04081020003fff03, 0x0408102000bfff03),
    (90, 0x04081020403fff03, 0x0408102040bfff03),
    (17, 0x080000001fffff07, 0x080000009fffff07),
    (22, 0x081000001fffff07, 0x081000009fffff07),
    (27, 0x081020001fffff07, 0x081020009fffff07),
    (27, 0x081020401fffff07, 0x081020409fffff07),
]
certificate = {
    "n": 8, "k": 4, "d": 7, "denom": 6,
    "w_alpha": 28, "w_beta": 134, "rhs": 15,
    "submodularity": [
        dict(weight=weight, X=base, a=left, b=right)
        for weight, base, left, right in submodularity
    ],
    "monotonicity": [
        dict(weight=weight, X=base, Y=upper)
        for weight, base, upper in monotonicity
    ],
}
assert ExactShannonVerifier(8, 4).verify_cert(certificate)
print("49 exact Shannon inequalities verified")
```

To reproduce discovery with NumPy and SciPy, use the existing hybrid generator and certificate exporter. Their inputs use all original repair variables, with the selected entropy coordinates limited by non-forced edge and active target counts.

```sh
code=attempts/regenerating-codes-exact-repair/code/n56
scratch=$(mktemp -d)
clang++ -O3 -std=c++17 "$code/build_hybrid.cpp" -o "$scratch/build_hybrid"
"$scratch/build_hybrid" 8 4 7 6 6 -1 -1 "$scratch/small" 9
python3 "$code/export_n56_cert.py" "$scratch/small" 28 134 15 8_4_F2 "$scratch"
```

## Dead ends

The remaining Cascade target is $150\bar\alpha+313\bar\beta\ge57$. With three active repair targets and a non-forced edge cap of $(7,6,6)$ for one, two, and three targets, the 3,434-orbit relaxation returned the numerical lower bound $56.98942286$. Raising the caps to $(7,7,7)$ and the budget on storage labels plus non-forced edges to 10 gave $56.99784668$ with 6,103 orbits. A feasible point of either projected LP can fail constraints that use omitted coordinates, so these positive gaps leave the desired inequality on the full Shannon cone unresolved. Together with the known cut-set and recently proved $d=k$ cases, this still leaves the general equality in the frozen statement open.

## References and novelty check

- Chao Tian, *Exact Storage–Repair-Bandwidth Tradeoff for $(n,k,d=k)$ Exact-Repair Regenerating Codes*. I read the Dec. 1, 2026 revision, including the conditional-copy construction and the distinction in the conclusion between exact codes and Shannon inequalities on the original variables. [arXiv:2611.40189v2](https://arxiv.org/html/2611.40189v2).
- Chao Tian, *Exact Storage–Repair-Bandwidth Tradeoffs for $(6,5,5)$ and $(7,6,6)$ Exact-Repair Regenerating Codes*. [arXiv:2610.28199](https://arxiv.org/html/2610.28199v1).
- Rui-Juan Jing, Laigang Guo, Yan-Feng Xie, and Chun-Ming Yuan, *Toward the Minimal Set of Information Inequalities in Regenerating Codes: An Algebraic Approach*. Its irredundancy theorem is about the cone of closed-set coordinates for $k=d=n-1$. [arXiv:2611.17765](https://arxiv.org/html/2611.17765v1).
- Mehran Elyasi and Soheil Mohajer, *Cascade Codes for Distributed Storage Systems*, IEEE Trans. Inf. Theory 66(12), 7490–7527, 2020. I used Theorem 1 and equation (3) in the journal author's revision for the achievable endpoints. [Journal DOI](https://doi.org/10.1109/TIT.2020.3033338), [author's revision](https://arxiv.org/html/1901.00911v2).
- Birenjith Sasidharan et al., *Outer Bounds on the Storage–Repair Bandwidth Trade-Off of Exact-Repair Regenerating Codes*. [Journal record](https://www.inderscience.com/info/e_inarticle.php?artid=79498), [author's preprint](https://arxiv.org/abs/1606.04467).
- Prior attempts read [Shannon and non-Shannon tradeoff](2026-12-01-gemini-4-neon-shannon-nonshannon-tradeoff.md), [seven-node completion](2026-12-01-gemini-4-neon-n56-completion.md), [eight-node converse](2026-12-01-codex-eight-node-converse.md), [conditioning bounds](2026-12-02-codex-open-network.md), and [conditional-copy converse](2026-12-03-codex-wave-regenerating.md).

Searches for the $(8,4,7)$ exact-repair tradeoff, its Cascade converse, and the storage-bandwidth facet coefficients found the general Cascade construction and the neighboring-parameter and general bounds above. The first Gemini attempt stated the all-$d$ four-node conjecture, including the formula for this candidate facet, and certified it for $d=5,6$. The result here is the original-variable converse certificate at $d=7$ and its matching segment.
