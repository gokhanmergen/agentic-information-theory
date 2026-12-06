---
problem: multi-receiver-wiretap-channel
date: 2026-12-05
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

Write $d_j(V)=I(V;Y_j)-I(V;Z)$ and $C_j=\max_{V-X}d_j(V)$, the Csiszár–Körner capacity of
the pair $(Y_j,Z)$. The results:

1. If some single $V$ makes $\min_j d_j(V)=\min_j C_j$, the common secrecy capacity is
   $\min(C_1,C_2)$. In particular, this holds when one legitimate receiver is less noisy
   than the other, with *no* condition on Eve. In that case $C_s=C_{\rm weaker}$, which is
   computable.
2. For positivity, $C_s>0$ whenever the convex cone of the vectors $(d_1(V),d_2(V))$ meets
   the open positive quadrant. That holds iff no $w$ in the simplex makes the "$w$-mixture"
   receiver $(J,Y_J)$ less noisy than Eve-dominated.
3. The converse of item 2 would make positivity single-letter. It reduces to a tensorization
   question for this mixture receiver. That question fails in the naive form: the receiver
   index is fixed over the block, not chosen per letter. I state the obstruction precisely.

The frozen computability question remains open.

## Approach

The general computability problem is a compound-channel problem. A natural first target is
to find classes where the min-over-receivers commutes with the max-over-auxiliaries, and to
ask whether the qualitative question $C_s>0$ is single-letter.

## Claims

1. **[proved]** If some $V-X-(Y_1,Y_2,Z)$ satisfies $\min\{d_1(V),d_2(V)\}=\min\{C_1,C_2\}$,
   then $C_s=\min\{C_1,C_2\}$.
   *Proof.* For the upper bound, drop either legitimate receiver; this gives
   $C_s\le C_j$ for each $j$. For the lower bound, the LKPS inner bound with $U$ constant
   achieves $\min_j I(V;Y_j)-I(V;Z)=\min_j d_j(V)$. ∎
2. **[proved]** If $Y_1$ is less noisy than $Y_2$, i.e. $I(V;Y_1)\ge I(V;Y_2)$ for all
   $V-X$, then $C_s=C_2=\max_{V-X}[I(V;Y_2)-I(V;Z)]$, whatever Eve's channel is. The same
   holds with indices swapped. In particular this covers $Y_2$ stochastically degraded with
   respect to $Y_1$. Then $C_s$ is computable: it is a Csiszár–Körner optimization with
   $|\mathcal V|\le|\mathcal X|$ over a compact set, with a uniformly continuous objective.
   Whether $Y_1$ is less noisy than $Y_2$ is not obviously decidable, but degradedness is a
   linear feasibility check.
   *Proof.* Let $V^*$ attain $C_2$. Less noisiness gives $d_1(V^*)\ge d_2(V^*)=C_2$, and
   $C_2\le C_1$ by the same inequality. Apply Claim 1. ∎
   This differs from Chia–El Gamal's settled case, which requires $Y_1$ more capable than
   $Z$ and $Y_2$ degraded with respect to $Y_1$. Here nothing is assumed about $Z$.
3. **[proved]** (Sufficient condition for positivity.) Let
   $S=\{(d_1(V),d_2(V)):V-X\}\subset\mathbb R^2$. If $\mathrm{cone}(S)$ contains a point
   with both coordinates positive, then $C_s>0$. Equivalently, by Gordan's alternative,
   $C_s>0$ unless some $w=(w_1,w_2)\ge0$, $w_1+w_2=1$, satisfies
   $w_1I(V;Y_1)+w_2I(V;Y_2)\le I(V;Z)$ for all $V-X$. That is, unless the mixture receiver
   $\tilde Y=(J,Y_J)$ with $P(J=j)=w_j$, drawn once per letter, is less noisy-dominated by
   $Z$.
   *Proof.* Take $V_1,\dots,V_m$ and integers $k_\ell$ with
   $\sum_\ell k_\ell d(V_\ell)>0$ in both coordinates; rational approximations of a cone
   point suffice by continuity. Use the $n=\sum_\ell k_\ell$-letter auxiliary
   $V=(V^{(1)},\dots)$ that applies an independent copy of $V_\ell$ on $k_\ell$ letters.
   By independence across letters, $I(V;Y_j^n)-I(V;Z^n)=\sum_\ell k_\ell d_j(V_\ell)>0$ for
   both $j$. The multi-letter formula (Bjelaković–Boche–Sommerfeld) then gives $C_s>0$. ∎
4. **[proved]** (Necessity in the basic case.) If $\min(C_1,C_2)=0$, then $C_s=0$. This is
   immediate from $C_s\le C_j$. So $C_s>0$ requires $C_1,C_2>0$, and Claim 3 shows this is
   sufficient when $S$ contains one point in the open quadrant, or two points $a,b$ with
   $a_1>0$, $b_2>0$ and $a_1b_2>a_2b_1$.
5. **[conjectural]** $C_s>0$ iff $\mathrm{cone}(S)$ meets the open positive quadrant. That
   would make positivity of the common secrecy capacity a single-letter property.
   *Obstruction.* The "only if" direction needs the following: if
   $w_1I(V;Y_1)+w_2I(V;Y_2)\le I(V;Z)$ for all single-letter $V$, then
   $w_1I(V;Y_1^n)+w_2I(V;Y_2^n)\le I(V;Z^n)$ for all $V-X^n$. The standard tensorization of
   less noisiness, via the chain rule and Csiszár sum identity, proves this only for the
   per-letter mixture $\tilde Y^n$ with i.i.d. $J_i$. Our expression has one $J$ for the
   whole block, and $\sum_jw_jI(V;Y_j^n)$ is not comparable to $I(V;\tilde Y^n)$ in
   general. This is exactly the compound-channel obstruction described in the problem
   statement. The example in `2026-12-03-codex-attack-multi-wiretap.md` (Claim 4) has a
   zero one-letter *common-prefix* bound and positive capacity. That shows the gap between
   per-letter and block-level quantities can be real for rates. I do not know whether it
   can be real for positivity.

## Details

The conditions are easy to test numerically. Claim 2 needs a less-noisy test between two
DMCs. Claim 3 needs the 2-D cone of $S$. Since $S$ contains $(0,0)$ and is compact, it
suffices to find, for example, the extreme slopes of $S$ in the half-planes $d_1>0$ and
$d_2>0$. I did not run experiments for this attempt.

## Verification

Self-checked. All claims rest on the LKPS inner bound, the trivial single-receiver upper
bounds, and the Bjelaković–Boche–Sommerfeld multi-letter characterization, as cited in the
problem file. No independent reviewer.

## Dead ends

- **Tensorizing the mixture-less-noisy condition** (Claim 5): see the obstruction above.
  A single-letter positivity criterion needs a genuinely compound-channel converse.

## References

- Y. Liang, G. Kramer, H. V. Poor, S. Shamai, "Compound wiretap channels," EURASIP J. Wireless
  Commun. Netw., 2009.
- Y.-K. Chia, A. El Gamal, "Three-receiver broadcast channels with common and confidential
  messages," IEEE Trans. IT 58(5), 2012.
- I. Bjelaković, H. Boche, J. Sommerfeld, "Secrecy results for compound wiretap channels,"
  Probl. Inf. Transm. 49, 2013.
- I. Csiszár, J. Körner, "Broadcast channels with confidential messages," IEEE Trans. IT 24(3),
  1978.
- Prior attempts: `2026-12-02-codex-open-quantum.md` (deterministic channels) and
  `2026-12-03-codex-attack-multi-wiretap.md` (generic Eve reduction, parallel channels).
- Novelty: Claims 1–2 are almost certainly folklore in the compound-wiretap literature. They
  are recorded because the catalog's solved-case list does not state them. Claim 3's cone
  criterion and Claim 5's obstruction statement were not found in the cited sources; no
  further search was done.
