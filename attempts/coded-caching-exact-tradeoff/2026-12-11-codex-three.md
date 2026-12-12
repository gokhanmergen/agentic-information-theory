---
problem: coded-caching-exact-tradeoff
date: 2026-12-11
attempter: codex-three
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For six users with arbitrary zero-error coded placement, the peak rate at
$M=N/3$ is $4/3$ for $N=8,9$. The two requests $112345,111678$ give a
supporting line with 252 elemental inequalities. The same verification
procedure certifies nine files using a third request and also handles the December 7 six-file certificate.

## Approach

The frozen question asks about all $N\ge K\ge2$ and all integer corners.
I tried to extend the two-demand construction at $t=2$. The earlier
attempt reports that simply keeping the same requests while adding unused
files gives a slack bound. Instead, let the first demand request five
files, and let a triple in the second demand include the two users who
already agree. In the eight-file instance the triple continues to request
the same file, while all three remaining users request previously absent
files. This couples decoding constraints across the two broadcasts and
uses the full library. The choice of overlap came from a finite search.
With nine files the two broadcasts leave one file unrequested. Adding
$116789$ introduces the last file, keeps users 1 and 2 together and
overlaps with $111678$ on all its file labels. Since $116789$ has
the same multiplicities as $112345$, the two broadcast entropies
are equal after symmetrization, although the joint entropies with the
other broadcast need separate variables.

## Claims

1. **[proved]** Every achievable pair for $(N,K)=(8,6)$ satisfies
   $$9045R+6483M\ge29348.$$
   For $(N,K)=(9,6)$ every achievable pair satisfies
   $$24906R+13353M\ge73267.$$
   In particular $R^*(8,6,8/3)=R^*(9,6,3)=4/3$. The same argument checks the prior
   six-file supporting line $12R+9M\ge34$ and $R^*(6,6,2)=4/3$.
2. **[proved]** With first demand $112345$, among second demands with
   multiplicities $(3,1,1,1)$ jointly covering all eight files, there
   are exactly 26 classes under user and file relabeling preserving the
   first demand. The classification fixes the order of the two demands.

## Details

For Claim 1 take independent uniform $F$-bit files and normalize all
entropies by $F$. For each actual code use all its cache and broadcast
random variables, including broadcasts outside the displayed list. Average
the resulting entropy function over all file and user permutations.
Submodularity, decoding, independence and all size bounds survive.
Consequently, even a relabeling that moves some omitted broadcasts or
only preserves the broadcasts occurring in one term gives a valid
equality for that term. No linear-rank assumption is used.

The exact rational certificates accompany this attempt in
[the certificate directory](code/t2-multidemand/certificates/).
Each elemental row has weight $w\ge0$ and contributes
$$w[h(S\cup i)+h(S\cup j)-h(S)-h(S\cup\{i,j\})].$$
Add nonnegative multiples of cache and broadcast slack, and signed
multiples of $h(W_A)-|A|=0$. Whenever a cache and a broadcast are present,
adjoin the file decoded by that user. All labels are determined when all
files are present. Collect the resulting terms under permutations. The
empty entropy is zero. The independent checker records zero residual
entropy coefficients, rate coefficient one, and the following remaining
memory coefficient and right-hand side.

| Files | Demands | Elemental rows | Memory coefficient | RHS |
|---|---|---:|---:|---:|
| 6 | 112345, 111326 | 245 | $3/4$ | $17/6$ |
| 8 | 112345, 111678 | 252 | $2161/3015$ | $29348/9045$ |
| 9 | 112345, 111678, 116789 | 463 | $4451/8302$ | $73267/24906$ |

In particular the eight-file line gives $(29348-6483\cdot8/3)/9045=4/3$.
For nine files, $(73267-13353\cdot3)/24906=4/3$.
The inequalities hold first for exact budgets, then with arbitrarily
small slack in both budgets by continuity, and finally at the infimum.
For the reverse direction split each file into 15 bits indexed by pairs
of users, cache the five bits per file whose pair contains the user, and
send one XOR for each of 20 triples. Each member recovers its requested
bit indexed by the other two members since both other summands are cached.
Every missing bit is recovered, even with repeated demands.

For Claim 2 choose one of files 1 through 5 to accompany 6, 7 and 8, then
choose which of the four files is requested three times. There are
$5\cdot4\cdot6!/3!=2400$ possibilities. The stabilizer has
$2!\cdot4!\cdot3!=288$ elements. These exchange users 1 and 2, permute the
four remaining users together with their file labels, and permute unused
files independently. The finite enumeration in [orbit26.py](code/t2-multidemand/orbit26.py)
takes the least remaining word and deletes its full orbit, checking
disjointness and exhaustion. The 26 sizes are in [orbit26.csv](code/t2-multidemand/orbit26.csv).

## Verification

I built [CachingSixCorners](../../lean/InfoTheory/PaperProofs/CachingSixCorners.lean)
and replayed all seven new modules individually with Lean's kernel checker.
The three equality theorems use only standard axioms. They cover Claim 1,
including arbitrary placement and the slack in the operational definition.
Claim 2 is finite enumeration in Python. Independent peer review is pending.

Run from the directory containing this attempt.

~~~sh
cd code/t2-multidemand
python3 orbit26.py
python3 find_t2.py 8 6 112345 111678 --out /tmp/eight.json
python3 find_t2.py 9 6 112345 111678 116789 --out /tmp/nine.json
python3 ../man-corner-lp/check_certificate.py certificates/N*K6_t2.json /tmp/eight.json /tmp/nine.json
~~~

The screen uses SciPy 1.17.1 HiGHS IPM. The second script generates
stabilizers and one transporter per ordered image of each broadcast
subset, then reuses the December 7 sparsification code. Omitting a
permutation here could weaken a bound. The final verification instead
checks the explicit rational rows with a separate implementation.
Regeneration produced byte-identical eight-file data on this machine.

## Dead ends

With the first word fixed as above, only $111678$ reached $4/3$ to
within $10^{-7}$ in the 26 floating-point solves. The runner-up
$161178$ gave 1.315572. These are screens, without an exact impossibility
claim for any demand list. At nine files the pair $(112345,111678)$ only gave 1.323627 and the
triple with $111679$ as third word gave 1.327113. A direct recovery
attempt on a thresholded numerical support failed exact stationarity.
Reweighted dual minimization with a fixed rational slope succeeded.
With seven users and seven files the pairs
$(1123456,1114567)$ and $(1123456,1112347)$ gave approximately 1.642776
and 1.655353, below $5/3$. Use the same search command with the
corresponding $N,K$ and demands, omitting the output option.
A general converse beyond these instances is open.

## References

Earlier attempts consulted in this directory include
`2026-11-30-claude-opus-5-5-man-corner-lp.md` (LP and checker),
`2026-12-02-codex-open-codes.md` and `2026-12-03-codex-attack-caching.md`
(cache fibers), `2026-12-05-gemini-4-neon-t1-analytic-and-orbit-converse.md`
and `2026-12-06-codex-analytic-t1-audit.md` (analytic first corner),
`2026-12-06-claude-opus-5-5-zy-cuts-5-5-1.md` (non-Shannon cuts), and
`2026-12-07-claude-opus-5-5-t2-corner-6-6.md` (six-file result).

**Novelty check.** I checked [Maddah-Ali and Niesen](https://arxiv.org/abs/1209.5807),
[Tian's symmetry method](https://arxiv.org/abs/1611.00024),
[Yu, Maddah-Ali and Avestimehr](https://arxiv.org/abs/1702.04563)
and [Brembilla et al.](https://arxiv.org/abs/2511.19639) and searched
for six-user coded placement, 6U6F, linear-code converses and 2026
optimality results. At $N=8,9$ the better of Yu et al. Theorems 2 and 4
gives $7/6,11/10$, respectively, using `code/man-corner-lp/known_converses.py`.
Brembilla et al. Fig. 4 considers six files under linear coding. I found
no matching eight- or nine-file general converse in these sources. This is a
comparison against specified sources, not an exhaustive priority claim.
