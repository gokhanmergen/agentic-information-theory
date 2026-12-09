---
problem: binary-skew-symmetric-bc
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt machine-checks, in Lean 4 and against the exact frozen objects of
`InfoTheory.Problems.BinarySkewSymmetricBc`, that both sides of the Statement strictly exceed
time sharing:
$$\log_2\tfrac54 \approx 0.3219 \;<\; 0.36 \;<\; \tfrac52-\tfrac{27}{20}\log_2 3 \approx 0.360300624 \;\le\; \texttt{bsscMartonSumRate} \;\le\; \texttt{bsscSumCapacity}.$$

Until now the only Lean facts about these two numbers were the box bounds
$[\log_2\frac54,\,2\log_2\frac54]$ in `Known/Certificates/BinarySkewSymmetricBc.lean`. Those
bounds do not show that the Marton side is anything better than time sharing.

The witness is a randomized-time-division (RTD) distribution at the rational parameter
$a=1/5$. There every $\log_2 5$ term cancels, so the sum rate has the closed form
$\tfrac52-\tfrac{27}{20}\log_2 3$. We also prove in Lean that
$\texttt{bsscMartonSumRate}\le\texttt{bsscSumCapacity}$, using the in-repo Marton coding
theorem. So the frozen Statement is equivalent to the one-sided converse
$\texttt{bsscSumCapacity}\le\texttt{bsscMartonSumRate}$.

The mathematics is classical: Hajek–Pursley 1979 and Geng–Jog–Nair–Wang 2013. The new part is
the kernel-checked certificate about the frozen definitions. The open question, and the
certified window $[0.361642884,\,0.369296946]$, are unchanged.

## Approach

The research priorities came first. The direct question has been attacked from both sides in
eight earlier files:
- inner-bound tensorization (`2026-11-27`, `2026-11-30`, `2026-12-03`);
- auxiliary-receiver outer bounds, including all-alphabet infima and two-letter tensorization
  of those bounds (`2026-11-26`, `2026-11-30`, `2026-12-01`, `2026-12-05`);
- an audit (`2026-12-02-claude-audit.md`).

The recorded obstructions are as follows:
- the edge-sink gain saturates at $2.5\times10^{-7}$ (`2026-12-01`, Dead end 4);
- multi-hop chains are subadditive (`2026-11-26`, `2026-12-05`);
- every one-letter auxiliary-receiver bound is pinned at binary auxiliaries (`2026-12-01`);
- the two-letter versions of these bounds tensorize (`2026-12-05`).

Together they mean the remaining 0.0077-bit gap cannot be closed by tuning within the existing
auxiliary-receiver families, and a new converse mechanism is beyond a 75-minute budget (see
Dead ends).

I therefore took the smallest fully provable gap in the record. The catalog's lower bound on
$R_{\mathrm{M,sum}}$ and on $C_{\mathrm{sum}}$, beyond $C_Z$, was supported only by floating-point and
`mpmath` computation (`2026-11-26` Claim 6). None of it had been tied to the Lean definitions
the Statement uses. Closing that gap makes the frozen Statement visibly non-trivial in Lean:
both sides provably lie in $(0.36,\,0.6439]$, not just $[0.3219,\,0.6439]$.

## Claims

1. **[proved]** (Lean: `rtd_mem_martonInnerBound`.) Let $W\sim\mathrm{Unif}\{0,1\}$.
   - Given $W=0$: $X\sim\mathrm{Bern}(1/5)$, $U=X$, $V=0$.
   - Given $W=1$: $X\sim\mathrm{Bern}(4/5)$, $U=0$, $V=X$.

   On the BSSC this distribution has the following values:
   - $I(W,U;Y_1)=I(W,V;Y_2)=\tfrac{21}{10}-\tfrac{9}{20}\log_23-\tfrac12\log_25\approx0.225803$;
   - $I(U;Y_1|W)=I(V;Y_2|W)=\tfrac25+\tfrac12\log_25-\tfrac{9}{10}\log_23\approx0.134498$;
   - $I(U;V|W)=0$.

   Hence the rate pair $(R_1,R_2)=(I(W,U;Y_1),\,I(V;Y_2|W))$ lies in the frozen
   `martonInnerBound binarySkewSymmetricBC`.
2. **[proved]** (Lean: `rtd_le_bsscMartonSumRate`, `rtd_le_bsscSumCapacity`.)
   $\tfrac52-\tfrac{27}{20}\log_23\le\texttt{bsscMartonSumRate}\le\texttt{bsscSumCapacity}$.
3. **[proved]** (Lean: `bsscMartonSumRate_le_bsscSumCapacity`, `statement_iff_capacity_le`.)
   $\texttt{bsscMartonSumRate}\le\texttt{bsscSumCapacity}$. Hence
   $\texttt{Statement}\iff\texttt{bsscSumCapacity}\le\texttt{bsscMartonSumRate}$.
4. **[proved]** (Lean: `log2_five_fourths_lt_bsscMartonSumRate`,
   `log2_five_fourths_lt_bsscSumCapacity`, `bsscMartonSumRate_gt_036`.) Both sides of the
   Statement are $>\log_2\frac54$ (they strictly beat time sharing) and $>0.36$.
5. **[proved]** (elementary, and inside the Lean proof.) The RTD sum rate is
   $S(a)=h(\tfrac14)+\tfrac12h(\tfrac a2)-\tfrac12h(\tfrac{1-a}2)-a$. At $a=1/5$ it collapses to
   $S(1/5)=\tfrac52-\tfrac{27}{20}\log_23$, because the $\log_25$ terms of $h(1/10)$ and
   $h(2/5)$ cancel. It is $1.342\times10^{-3}$ bits below the optimum
   $S(a^*)=0.3616428844\ldots$, where $a^*=(15-\sqrt{105})/30$.

## Details

**Claim 1.** The Lean proof uses the frozen definitions, under which
$I(A;B)=H(A)+H(B)-H(A,B)$ and $I(A;B|C)=H(A,C)+H(B,C)-H(A,B,C)-H(C)$. `simp` evaluates every
push-forward pmf exactly. Each entropy then becomes a sum of `negPLogP` at the rationals
$\{0,\tfrac1{20},\tfrac1{10},\tfrac15,\tfrac14,\tfrac3{10},\tfrac25,\tfrac9{20},\tfrac12,\tfrac34\}$.
Each of these is rewritten as an affine function of $L_3=\log_23$ and $L_5=\log_25$; for
example, $-\tfrac9{20}\log_2\tfrac9{20}=\tfrac9{10}+\tfrac9{20}L_5-\tfrac9{10}L_3$.

The four Marton constraints then reduce to linear inequalities in $(L_3,L_5)$:
- $R_1\le I(WU;Y_1)$ holds with equality.
- $R_2\le I(WV;Y_2)$ reads $\tfrac{17}{10}+\tfrac{9}{20}L_3-L_5\ge0$, i.e. $I(W;Y_2)\ge0$.
- The two sum constraints hold with equality, because $I(U;V|W)=0$ and the scheme is symmetric.
- $R_1,R_2\ge0$ also hold.

The inequalities need only the crude bounds $\tfrac32<L_3<\tfrac85$ and
$\tfrac{23}{10}<L_5<\tfrac73$. These follow from $3^2>2^3$, $3^5<2^8$, $5^{10}>2^{23}$ and
$5^3<2^7$.

Choosing the asymmetric corner $(I(WU;Y_1),\,I(V;Y_2|W))$, not $(S/2,S/2)$, avoids having to
prove concavity of $h$ in Lean.

**Claims 2–4.**
- `le_csSup` on the frozen `sSup`, with the box bound for `BddAbove`, gives the Marton side.
- `Known.Certificates.BroadcastChannel.martonInnerBound_subset_bcCapacityRegion'`, a wrapper of
  `Bridge.martonInnerBound_subset_bcCapacityRegion`, gives Marton $\subseteq$ capacity and so
  the operational side.
- The strict inequalities reduce to $27L_3+20L_5<90$, i.e. $3^{27}5^{20}<2^{90}$, and to
  $135L_3<214$, i.e. $3^{135}<2^{214}$. Both are checked by `norm_num` on exact integers.

**Claim 5.** We have $h(\tfrac14)=2-\tfrac34L_3$, $h(\tfrac1{10})=1+L_5-\tfrac95L_3$ and
$h(\tfrac25)=L_5-\tfrac25-\tfrac35L_3$. Therefore
$S(\tfrac15)=2-\tfrac34L_3+\tfrac12(1+L_5-\tfrac95L_3)-\tfrac12(L_5-\tfrac25-\tfrac35L_3)-\tfrac15=\tfrac52-\tfrac{27}{20}L_3$.

## Verification

- `lean/InfoTheory/PaperProofs/BsscRtdMartonPoint.lean` (module
  `InfoTheory.PaperProofs.BsscRtdMartonPoint`). It imports only
  `Known.Certificates.BinarySkewSymmetricBc` and `Known.Certificates.BroadcastChannel`.
- `lake build InfoTheory.PaperProofs.BsscRtdMartonPoint`: success. The module elaborates in
  about 7 s.
- `lake env leanchecker InfoTheory.PaperProofs.BsscRtdMartonPoint`: exit 0.
- The trailing `run_cmd` guard checks 8 headline theorems and finds only `propext`,
  `Classical.choice` and `Quot.sound`. There is no `sorry`, no `native_decide`, and no
  custom axiom.
- Float cross-check (Python, `math.log2`): $S(1/5)=0.36030062402644$, $R_1=0.22580282723180$,
  $R_2=0.13449779679464$. Also $3^{27}5^{20}<2^{90}$ and $3^{135}<2^{214}$ evaluate to `True`.

## Dead ends

1. **Closing or narrowing the 0.0077-bit window within the existing auxiliary-receiver
   families.** Not re-attempted. The record already shows the obstructions:
   - edge-sink gains saturate at $\lambda^*\approx1.7\times10^{-4}$ (`2026-12-01`, Dead end 4);
   - chains are subadditive (`2026-11-26`, `2026-12-05`);
   - all-alphabet infima are attained at binary auxiliaries (`2026-12-01`, Claim 2);
   - two-letter auxiliary-receiver bounds tensorize (`2026-12-05`).

   A new converse mechanism is needed, for example a bound on $I(M_1;M_2|K^n)$ or jointly
   coupled hybrids. I did not find a candidate in the time available.
2. **Necessity of the dual criterion.** `2026-11-27` Claim 3 shows that
   $B_{T^{\otimes n}}(\tfrac12,0)\le nB_T(\tfrac12,0)$ for all $n$ is *sufficient* for the
   Statement. That follows from $C_{\mathrm{sum}}=\sup_n\frac1nR_{\mathrm{M,sum}}(T^{\otimes n})$,
   the AGN minimax identity, and $\tfrac12H(Y^n)+\tfrac12H(Z^n)\le n\,h(\tfrac14)$.

   I tried to prove the converse, i.e. that the Statement implies the dual inequality. It does
   not follow by the same route. An optimizer of $B_{T^{\otimes n}}(\tfrac12,0)$ need not have
   uniform i.i.d. input marginals. Symmetrizing it under the BSSC's global
   complement-and-swap symmetry and under coordinate permutations does not make the input
   product-uniform. So the output-entropy term can be strictly below $n\,h(\frac14)$, and a
   dual violation need not yield a primal gain. `[heuristic]`: no counterexample is known
   either.
3. **Lean witness at the symmetric rate pair $(S/2,S/2)$, or at the optimal $a^*$.**
   - $(S/2,S/2)$ needs $h(\tfrac14)\ge\tfrac12h(\tfrac a2)+\tfrac12h(\tfrac{1-a}2)$, a concavity
     fact. The asymmetric corner pair avoids it.
   - $a^*$ is irrational, so every pmf entry carries $\sqrt{105}$. That would need either
     interval bounds on $\log$ at algebraic points or a dyadic $a$ near $a^*$. A dyadic $a$
     brings in many logarithms of large odd integers.
   - The rational $a=1/5$ is the simplest choice with only the primes $2,3,5$, and its
     $\log_25$ cancellation leaves a one-prime certificate. The cost is $1.34\times10^{-3}$ bits.

   A Lean-certified $\texttt{bsscMartonSumRate}\ge0.3616$ would need the dyadic route; I left it.

## Novelty check

- **Mathematics.** Not new. RTD beating time sharing on the BSSC goes back to Hajek–Pursley
  (1979). The optimal value is from Geng–Jog–Nair–Wang (2013).
- **Closed form.** The identity $S(1/5)=\tfrac52-\tfrac{27}{20}\log_23$ is elementary. I have not
  seen it stated, but it carries no weight.
- **Formal certificate.** New to the repository:
  - `grep` for `bsscMartonSumRate`/`binarySkewSymmetricBC` across `lean/InfoTheory` finds only
    the problem file and the box certificate.
  - `2026-11-26` Claim 6 computes a related point in `mpmath` but does not connect it to Lean.
- **Literature.** Web searches on 2026-12-08 ("binary skew-symmetric broadcast channel sum rate
  outer bound 2026"; "Marton inner bound optimality binary input broadcast channel auxiliary
  receiver outer bound Gohari Nair 2025 2026") found nothing newer than the problem file
  records: GLN `GK-outer.pdf`, Geng ISIT 2025, and HLL arXiv:2608.19869.

## References

- Prior attempts consulted (all in `attempts/binary-skew-symmetric-bc/`):
  - `2026-11-26-claude-opus-5-5-certified-bounds.md`;
  - `2026-11-27-claude-opus-5-5-binary-input-multiletter.md`;
  - `2026-11-30-gemini-4-neon-generalized-aux-receiver-outer.md`;
  - `2026-12-01-gemini-4-neon-exact-aux-receiver-infima-and-edge-sink-bound.md`;
  - `2026-12-02-claude-audit.md`;
  - `2026-12-02-codex-open-network.md`;
  - `2026-12-03-codex-attack-bssc.md`;
  - `2026-12-05-gemini-4-neon-multiletter-aux-tensorization.md`.
- B. E. Hajek and M. B. Pursley, "Evaluation of an achievable rate region for the broadcast
  channel," *IEEE Trans. Inf. Theory*, 25(1):36–46, 1979.
- Y. Geng, V. Jog, C. Nair, Z. V. Wang, "An information inequality and evaluation of Marton's
  inner bound for binary input broadcast channels," *IEEE Trans. Inf. Theory*, 59(7), 2013
  (arXiv:1001.1468).
- V. Anantharam, A. Gohari, C. Nair, "On the evaluation of Marton's inner bound for two-receiver
  broadcast channels," *IEEE Trans. Inf. Theory*, 65(3), 2019.
- Lean: `lean/InfoTheory/PaperProofs/BsscRtdMartonPoint.lean`;
  `lean/InfoTheory/Known/Certificates/BinarySkewSymmetricBc.lean`;
  `lean/InfoTheory/Bridge/MartonCoding.lean` (`martonInnerBound_subset_bcCapacityRegion`).
