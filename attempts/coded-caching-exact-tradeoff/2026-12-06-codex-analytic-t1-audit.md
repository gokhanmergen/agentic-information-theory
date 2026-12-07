---
problem: coded-caching-exact-tradeoff
date: 2026-12-06
attempter: codex
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The analytic $t=1$ proof in `2026-12-05-gemini-4-neon-t1-analytic-and-orbit-converse.md` gives the stated zero-error coded-placement converse after correcting two intermediate identities. At the MAN corner, it improves the full peak-rate envelope of Yu, Maddah-Ali and Avestimehr (YMA, 2019), Theorem 2, for the $\lfloor(K-1)/2\rfloor$ integer file counts below $\binom K2$ in the claimed range. The small case $(5,4)$ is an independent proof of a corner already covered by YMA Theorem 4.

## Approach

I checked the argument from code symmetrization to the operational achievability infimum, derived the credit calculation independently, and evaluated the YMA peak-rate envelope at $M=N/K$. The Lean development reuses the finite polymatroid from the MBR facet proof and builds its rank directly from the zero-error codes in the frozen definition.

## Claims

1. **[proved]** The five homogeneous inequalities, $B_1(0)$, and both prefix variants of $G_d$ follow from finite Shannon submodularity and the decoding, symmetry and full-library identities on their stated domains.
2. **[proved]** For $K\ge7$ and $(K-1)^2\le 2N$, $N\le\binom K2$, and at $(N,K)=(5,4),(13,6)$, every achievable pair satisfies
   $$
   R+\frac{K(K-2)+K\,2^{-(K-3)}}{2N}M\ge K-\frac32+2^{-(K-2)}.
   $$
   The MAN pair-XOR code attains $R=(K-1)/2$ at $M=N/K$ in the frozen zero-error model.
3. **[proved]** At $M=N/K$ the improvement over YMA Theorem 2 is $(\binom K2-N)/(K(N-1))$, positive for $N<\binom K2$ and zero at the common endpoint. YMA Theorem 4 already gives the exact $(5,4)$ corner.

## Details

### 1. Shannon reduction

Put the uniform law on the file library and divide every entropy by the file size. A relabeling sends $d$ to $\pi\circ d\circ\sigma^{-1}$, so it preserves decoding, joint file entropies, the cache and broadcast ceilings, and the library entropy upper bound. The finite average preserves these properties and submodularity. The frozen problem defines operational achievability using deterministic zero-error encoders and decoders with slack in both budgets. The auxiliary caching polymatroid is derived from each such code.

For the MAN centering profile, use one bit of each file per user. With a distinct demand the pair XORs have disjoint supports. Given $m$ requested files, exactly $\binom m2$ XORs are determined, giving a requested-file and broadcast contribution of $(K-1)/2+m-\binom m2/K$. If a cache's requested file is already given, its bits belonging to requested files follow using the broadcast. Its bits of still-unknown unrequested files contribute $(N-K-r)/K$. The cache-only profile counts the raw cached bits outside the $f$ full files.

In IWXr and IWXd, add the broadcast and one new file. In IZX, add the broadcast and the new cache, then add its decoded file and swap the cache into its canonical position. In IZZoo, both cache labels have their requested files present, so exchanging the added labels preserves the conditioning variables. In IZZon, the new cache decodes one extra file in each joint set containing it. A simultaneous user-file swap then puts those sets in canonical position. The MAN increments cancel in all five inequalities. These five suffice for the telescope. Other zero-slack families exist, including submodularity in the unrequested-file count of $g$.

Sum IZX along the diagonal and then IWXr to the full-library boundary to get $B_1(0)$. For $G_d$, write $A_j=\tilde g(j-1,j,r)$, $B_j=\tilde g(j-d,j,r)$ and $p_j=((d-1)/d)^{j-k_0}$. Cache concavity and IWXd control $A_j$, while IZX controls $B_j$. Applying concavity in the weighted state $(1-p_{j-1})B_j+p_{j-1}A_j$ yields the next weights $1-p_j$ and $p_j$. The state starts with $p_{k_0}=1$ after the prefix and horizontal shift, and ends at the same full-library boundary as $B_1(0)$. This gives the closed-form sum directly. The proof includes the empty telescope at $k_0=K-1$ and both extreme values of $r$.

### 2. Corrected analytical certificate

Write $b=K-2$, $q=1/2$ and $\beta_u=q^{u-2}$. The two corrections are as follows.

- At $u=b$, the bracket in the credit increment is $-2+3\beta_{K-1}$. Expanding $(1-\beta_{K-1})(N-b-2)-(1-2\beta_{K-1})(N-b)-\beta_{K-1}(N-b-1)$ gives this value.
- For $t\ge1$, $\sum_{u=2}^{t}u(u-4)q^u=-1/2-(t^2-2)q^t$. Both sides vanish at $t=1$, and the difference of the right side between $t$ and $t-1$ is $t(t-4)q^t$.

Together with the first geometric sum in the original attempt, this gives
$$
U_t=2N+1-t(t+1)+(t^2-2-N(t+2))q^t,\qquad 1\le t<b .
$$
Add $b(-2+3q^{b-1})$ at $t=b$ and then $(b+1)E$, with $E=q^{b-1}(N-b-1)-1$. The result is the claimed $\Delta=2N-K(K-2)-Kq^{K-3}$. At $(N,K)=(13,6)$ the weights $D_2,D_3,D_4$ are $-25/8,-29/6,-49/8$, respectively. The identities affect the intermediate derivation while preserving the analytic conclusion.

The interior formula gives $U_t\le 2N$ because the coefficient of $q^t$ is nonpositive for $t<N$. The interior increments have the sign of $q^t(N-t+4)-2$, which decreases with $t$. The boundary increment is negative, so the minimum on $1\le t\le b$ is attained at an endpoint. The lower file-count condition gives $\Delta\ge0$, while the upper condition gives $E\le0$ and $U_1\ge\Delta$. At the other endpoint, $U_b-\Delta=-(b+1)E\ge0$. For $u\ge4$, $(U_{u-1}-\Delta)/u\le N/2$ while the terms subtracted in $D_u$ total at least $7N/12$. At $u=2,3$ substitute $U_1=(N-3)/2$ and $U_2=N-9/2$. Direct substitutions handle the two small cases.

Normalize by $N-f$ to obtain $y(u,f)$. File concavity gives monotonicity in $f$, and cache concavity gives $(u-1)y(u,f)/u\le y(u-1,f)$. Subtract the file-concavity term from each intermediate row, move the incoming coefficient $c_{u-1}$ by cache concavity and use file monotonicity with the two nonnegative weights $(1-\beta_u)(N-u)$ and $-D_u$. The resulting coefficient is $c_u$. At the last row the residual is $b c_b/(b+1)+E=0$. The top row is nonnegative because $y(K,f)\le0$. The proof yields
$$
2\bigl(\tilde g(0,0,0)+\tilde x(1,0)\bigr)\ge (\Delta/N)\tilde x(1,0).
$$
The positive coefficient $1-\Delta/(2N)$ allows substitution of the centered cache ceiling. The centered broadcast ceiling and the operational slack limit give the claimed tradeoff. MAN achievability uses file size $K$, a cache alphabet of size $2^N$, and a broadcast alphabet of size $2^{\binom K2}$. The pair-XOR decoder also works for repeated demands, as the frozen definition requires.

### 3. Primary-source comparison

Let $C_s=\binom s2$ and $A=s-1+\alpha$. The peak-rate family of YMA Theorem 2 has intercept $A$ with $\alpha\in[0,1]$. Its slope is the minimum over $1\le\ell\le s$ of
$$
-\frac{sA-C_s-C_\ell}{N-\ell+1}.
$$
The difference of consecutive positive slope magnitudes has the sign of $sA-C_s-C_\ell-\ell(N-\ell+1)$. The threshold $C_\ell+\ell(N-\ell+1)$ increases up to $s\le N$, so the first index satisfying the condition in the theorem attains the minimum slope. I read the authors' arXiv v2, Theorem 2 and Section V, and cross-checked the formula with Eq. (11.11) and Remark 11.6 in Yu's dissertation. The IEEE full text was unavailable through the browser. [IEEE publication](https://doi.org/10.1109/TIT.2018.2870566) · [Author version](https://arxiv.org/pdf/1702.04563) · [Yu dissertation](https://www.itsoc.org/sites/default/files/2022-06/361776.pdf#page=151)

For $s\le K-2$, $\ell=1$ bounds the line at $N/K$ by $s-s(s+1)/(2K)\le (K-1)/2-1/K$. For $s=K-1$, $sA-C_s\le C_K\le 2N-1$ throughout the requested range, so the minimizing index is at most $2$. The $\ell=1,2$ lines are nondecreasing in $\alpha$ at $M=N/K$ because $N>K$, so maximize at $\alpha=1$. For $s=K$, every $\ell$-line is nonincreasing in $\alpha$ at this memory, so maximize at $\alpha=0$. Both choices have $A=K-1$ and $sA-C_s=C_K$. When $N<C_K$, the minimizing index is $\ell=2$. When $N=C_K$, the first two lines agree. The envelope value is therefore
$$
\frac{K-1}{2}-\frac{C_K-N}{K(N-1)},
$$
which dominates the $s\le K-2$ bound since $C_K-N<N-1$. This comparison is at the corner. At $M=0$, YMA gives $K$, and the analytic line gives $K-3/2+2^{-(K-2)}$.

YMA Theorem 4 with $n=2,\alpha=2,\beta=1$ already settles $(5,4)$. For $K\ge5$ and $N\ge K$, no $n\le2$ satisfies its condition. Each admissible $n\ge3$ gives the line through consecutive MAN points $n-1,n$, strictly below the MAN point at $t=1$ because the MAN slopes are strictly increasing. Thus there are $\lfloor(K-1)/2\rfloor$ additional corners per $K\ge7$ relative to these two YMA theorems. The current analytic proof also recovers $(13,6)$, which is in the same source attempt's exact computational range. [YMA Theorem 4](https://arxiv.org/pdf/1702.04563) · [November 30 audit](2026-11-30-claude-opus-5-5-man-corner-lp.md)

Maddah-Ali–Niesen Theorem 1 and Section IV give the achievable point. Their Theorem 2 cut-set lower bound at $M=N/K$ is at most $\max_s s(1-s/K)\le K/4$, using $\lfloor N/s\rfloor\le N/s$. I read the February 2014 author version with the journal citation. Tian's published Proposition 1 shows that file- and user-symmetric codes suffice by splitting the block into $N!K!$ parts. Section 4 uses this symmetry to reduce the outer-bound LP. The contribution here is the parameter-uniform analytic combination of Shannon inequalities. [MAN journal](https://doi.org/10.1109/TIT.2014.2306938) · [MAN author version](https://arxiv.org/pdf/1209.5807) · [Tian journal](https://www.mdpi.com/1099-4300/20/8/603)

Wang–Lim–Gastpar Theorem 1, specialized to uniform independent requests in Eq. (3), also yields a worst-case converse. At $M=N/K$ its value is at most $K/4$ by $1-(1-1/N)^s\le s/N$. I read the January 2016 author version and checked the ITA proceedings metadata. Searches for coded-placement exact $t=1$ MAN converses also found a November 2026 preprint for row-wise placement, whose theorem assumes that placement restriction. The novelty comparison here is relative to the named sources. [Wang–Lim–Gastpar author version](https://arxiv.org/pdf/1601.05690) · [ITA publication](https://doi.org/10.1109/ITA.2016.7888186) · [Row-wise placement preprint](https://arxiv.org/abs/2611.03045)

## Verification

The Lean development is `lean/InfoTheory/PaperProofs/CodedCachingAnalyticT1.lean` and its support modules. `analytic_converse` targets `IsCodedCachingAchievable`, and `exact_corner` targets `codedCachingOptimalRate`. The arithmetic sign checks cover the range symbolically. Claim 3 is a comparison of published formulas on paper. I replayed the geometric and analytic portions of `code/verify_coded_caching_t1.py` with the parameter loops in its `main`. All 756 geometric certificates and all 186 analytic identities passed in exact arithmetic.

The explicit proof build and plain `lake build` passed. The top-module axiom guard and the individual `lake env leanchecker` replays passed for all eight new modules. The frozen statement lock, catalog check, and site build passed.

## Dead ends

The diagonal-only route via YMA Theorem 2 leaves the strictly positive gap in Claim 3 even after optimizing over every allowed user count and intercept. The added cache–cache concavity supplies the converse at these corners. The general $t=1$ and $t\ge2$ instances of the frozen statement remain open.

## References

- M. A. Maddah-Ali and U. Niesen, *Fundamental Limits of Caching*, IEEE Trans. Inf. Theory, 60(5), 2856–2867, 2014.
- C. Tian, *Symmetry, Outer Bounds, and Code Constructions: A Computer-Aided Investigation on the Fundamental Limits of Caching*, Entropy, 20(8), 603, 2018.
- Q. Yu, M. A. Maddah-Ali and A. S. Avestimehr, *Characterizing the Rate-Memory Tradeoff in Cache Networks Within a Factor of 2*, IEEE Trans. Inf. Theory, 65(1), 647–663, 2019.
- C.-Y. Wang, S. H. Lim and M. Gastpar, *A New Converse Bound for Coded Caching*, Proc. ITA, 2016.
- Prior attempts consulted include `2026-11-30-claude-opus-5-5-man-corner-lp.md`, `2026-12-02-codex-open-codes.md`, `2026-12-03-codex-attack-caching.md`, `2026-12-05-gemini-4-neon-t1-analytic-and-orbit-converse.md`, and `2026-12-06-claude-opus-5-5-zy-cuts-5-5-1.md`.
