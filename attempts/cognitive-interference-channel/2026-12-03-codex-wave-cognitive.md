---
problem: cognitive-interference-channel
date: 2026-12-03
attempter: codex-wave-cognitive
model: gpt-6.2-sol
type: full-solution-claim
status: unverified
---

## Summary

The Huang–Liu–Liu broadcast separation disproves universal tightness for the exact frozen cognitive region and for the region of the published Rini–Tuninetti–Devroye Theorem 7. The separation also holds on explicit cognitive channels with a binary primary input, strictly positive transitions, and both inputs affecting both receiver marginals. The argument gives an exact capacity and inner-region identity before perturbation. It uses the previously independently certified broadcast separation and does not constitute a Lean disproof.

## Approach

I first checked that Huang–Liu–Liu optimize Marton's private-message region with the common auxiliary, as required by the reviewed reduction for the exact frozen definition. To go beyond the degenerate primary and the previous effective-input lift, I added a private noisy observation of the primary input to its receiver. This independently advances its rate by exactly the point-to-point capacity, both operationally and in each single-letter region. Uniform conditional entropy continuity then gives a full-support counterexample.

## Claims

Let $V(y_1,y_2\mid z)$ be any DM broadcast channel and $P(t\mid x_1)$ a DMC of point-to-point capacity $c$, both on nonempty finite alphabets, and $F:\mathcal X_1\times\mathcal X_2\to\mathcal Z$ such that $F(x_1,\cdot)$ is onto for every $x_1$. Use the cognitive channel
$$
W((t,y_1),y_2\mid x_1,x_2)=P(t\mid x_1)V(y_1,y_2\mid F(x_1,x_2)).
$$
All rates and entropies below are in bits. Write $\mathcal C(V)$ for broadcast capacity, $\mathcal M(V)$ for the full private-message Marton region, and $S_c=[0,c]\times\{0\}$.

1. **[proved]** The cognitive operational region is $\mathcal C(V)+S_c$.
2. **[proved]** Both the frozen `rtdInnerBound W` and the closed, time-shared region of IEEE Theorem 7, including its conditional omissions of packing constraints, equal $\mathcal M(V)+S_c$.
3. **[proved]** Using the computer-assisted, independently rechecked Huang–Liu–Liu separation, there is an explicit finite cognitive channel with strictly positive rational transitions and a binary primary input for which both regions in Claim 2 miss an achievable rate pair. Both physical inputs affect both receiver marginals. No fixed primary symbol realizes the full set of joint channel rows.

## Details

### 1. Operational identity

For achievability, split the primary message into its broadcast part and its private-link part. Use a code for $P$ on the latter to choose $x_1^n$. Send the broadcast part and the cognitive message using a $V$ code whose effective input is realized by a right inverse of each row $F(x_1,\cdot)$. The cognitive encoder knows the primary codeword and can apply this right inverse coordinatewise. The two component decoders have their original marginal laws, and their union error is bounded by the sum of their errors. The product of two floored primary message-set sizes achieves any strictly smaller summed primary rate for large $n$, by choosing a smaller subset of composite messages with no larger average error. Taking closures gives the inclusion, with zero-rate cases realized by a singleton message set.

For the opposite inclusion, simulate $P^n$ by a noiseless message of rate arbitrarily close to $c$ and common randomness. This is the independent point-to-point channel replacement from network equivalence. The following elementary simulation suffices here. Take a reference output law $Q$ with $D(P(\cdot\mid x)\Vert Q)\le c$ for each input, using the information-radius formula for DMC capacity. For any fixed $x^n$, the sum of the $n$ log likelihood ratios relative to $Q^{\otimes n}$ has mean at most $nc$ and variance $O(n)$ under $P^n(\cdot\mid x^n)$, uniformly in $x^n$, since all finite log ratios on its support are bounded. Thus truncation at likelihood ratio $2^{n(c+\delta)}$ removes $o(1)$ mass uniformly, for each fixed $\delta>0$. Use $\lceil2^{n(c+2\delta)}\rceil$ independent shared proposals from $Q^{\otimes n}$, accepting each with probability given by its truncated likelihood ratio divided by $2^{n(c+\delta)}$. The first accepted proposal has the normalized truncated law conditional on success. Failure probability is at most $\exp[-(1-o(1))2^{n\delta}]$. Sending the accepted index, or a default on failure, uses rate at most $c+2\delta+o(1)$ and gives uniform $o(1)$ TV error.

Run a cognitive code with the simulator's output replacing the true tag. Given the primary and cognitive messages, the simulation randomness is independent of the broadcast channel, so the average union error remains $o(1)$. Fix a shared random seed with at most this error up to a vanishing slack. The simulator index is now a deterministic function of the primary message only. At least half of the primary messages have conditional average error at most twice the total average error, where conditional error averages over the uniform cognitive message. One index fiber contains at least $M_1/(2\lceil2^{n(c+2\delta)}\rceil)$ of these messages. A broadcast code over $V$ can restrict to this fiber, compute both cognitive input codewords centrally, and transmit $F$ coordinatewise. Receiver 1 knows the fixed simulated tag word, and receiver 2 keeps its decoder. This achieves any primary rate strictly below $R_1-c-2\delta$ when that number is positive, while retaining rate $R_2$. If it is nonpositive, take one good primary message. This argument uses the same blocklength and allows trimming to any required smaller message-set size, so it works for the all-sufficiently-large-blocklength convention of the frozen definitions. Let $\delta$ tend to zero and use closure. Thus $((R_1-c)^+,R_2)\in\mathcal C(V)$, which gives the claimed set inclusion.

### 2. Exact single-letter identities

**Frozen region.** Use the verified translation (1)–(11) of `2026-11-26-claude-opus-5-5-audit-and-bc-reduction.md`. Given a frozen witness, let $L=(Q,U_0,U_{2c})$, $A=(X_1,U_{1p})$, $B=U_{2p}$ and $Z=F(X_1,X_2)$. These are legitimate Marton auxiliaries $(L,A,B)$ and input $Z$ under $V$. Put
$$
J_1=I(L,A;Y_1),\quad J_2=I(L,B;Y_2),\quad I_1=I(A;Y_1\mid L),\quad I_2=I(B;Y_2\mid L),\quad K=I(A;B\mid L).
$$
By the chain rule the right side of covering constraint (5) is $\pi+K$, where $\pi=I(A;U_{2c}\mid Q,U_0)$ is the packing bonus. The output of the primary receiver is $(T,Y_1)$. In any packing expression with first auxiliary tuple containing $X_1$, the extra mutual information from $T$ is of the form $I(X_1;T\mid Y_1,\text{conditioning tuple})\le c$, since the conditional channel is still $P$.

Constraints (8) and (3) give $R_1\le J_1+c$, and (11) gives $R_2\le J_2$. Adding (8) and (9), then using (5), gives $R_1+R_2\le J_1+I_2-K+c$. Adding (6) and (11) and using (5) gives $R_1+R_2\le I_1+J_2-K+c$. If $R_1\ge c$, subtract $c$ from the primary rate and use the four Marton inequalities. If $R_1<c$, use $R_2\le J_2\le I(Z;Y_2)$ to achieve $(0,R_2)$ by a single-user Marton choice. This gives the upper inclusion and passes to closure, since $\mathcal M(V)$ is closed and bounded and $S_c$ is compact.

For the lower inclusion, take a frozen witness on the constant-primary channel whose cognitive input and outputs are exactly those of $V$. The earlier reviewed identity says its closed region is $\mathcal M(V)$. Now choose the physical $X_1$ independently of all base auxiliaries and the base input $Z$, using a capacity-achieving law for $P$. Use the row right inverse to realize $X_2$ jointly with $X_1,Z$. Covering terms and $\pi$ are unchanged by independence. Each of (6)–(8) gains exactly $I(X_1;T)=c$ and each left side includes the primary private rate. The cognitive receiver constraints (9)–(11) are unchanged. Increasing the primary private rate by any amount in $[0,c]$ proves the lower inclusion.

**Published Theorem 7.** In the IEEE paper, transmitter 2 is primary. Write $S=X_2^{\rm IEEE}$ for its input and use
$$
L=(U_{2c},U_{1c}),\qquad A=(S,U_{2pb}),\qquad B=U_{1pb},\qquad b_c=R'_{1c}.
$$
For a fixed time-sharing phase the equality (11a) is $b_c=I(U_{1c};S\mid U_{2c})$, and the covering right side of (11c) is $b_c+K$. With primary and cognitive rates renamed to the frozen ordering, (11d) with (11a) gives $R_1\le J_1+c$ and (11i) gives $R_2\le J_2$. The sum of (11d) and (11k), less (11c), gives $R_1+R_2\le J_1+I_2-K+c$. The sum of (11f) and (11i), less (11c), gives $R_1+R_2\le I_1+J_2-K+c$. If both total rates are positive, all four packing inequalities used here apply. If the primary rate vanishes, a positive cognitive rate ensures (11i) applies and gives the Marton cognitive axis. If the cognitive rate vanishes, a positive primary rate ensures (11d) applies and gives the Marton primary axis plus $c$. Thus the permitted omissions do not affect the inclusion. The formulas also average over auxiliary time sharing by absorbing it into $L$. Convexification of the closed single-letter region preserves the same upper inclusion.

For the lower inclusion first set $S$ and $U_{2c}$ constant on the ordinary broadcast channel, put the Marton common auxiliary in $U_{1c}$, use $U_{2pb},U_{1pb}$ for the private auxiliaries, and take $R_{2pa}=R'_{1c}=0$. The constraints become the standard Marton split/common-cloud inequalities. Explicitly, write the common rate as $x+y$ with $0\le x\le R_1$, $0\le y\le R_2$. For primary and cognitive private bin rates $a_1,a_2\ge0$, the four requirements are
$$
R_1-x+a_1\le I_1,\quad R_2-y+a_2\le I_2,\quad
R_1+y+a_1\le J_1,\quad R_2+x+a_2\le J_2,
$$
with $a_1+a_2\ge K$. If $K\le I_1+I_2$, eliminating these four variables gives exactly the four private-message Marton inequalities, as in the box/slab elimination of the earlier frozen audit. If $K>I_1+I_2$, the Marton sum bounds imply $R_1+R_2<\min\{I(L;Y_1),I(L;Y_2)\}$, and both messages can use the common layer alone. Thus every Marton point has a published-region witness. On the tagged channel choose the physical primary input independently of all base variables and use the row right inverse. Increase published $R_{2pa}$ by any amount up to $c$. The three packing constraints (11d), (11e), (11f) that contain this rate gain exactly $c$ from the tag. Constraints (11g), (11h) condition on the primary input and gain zero, and the cognitive receiver is unaffected. The embedding uses all packing constraints, so it does not require a conditional omission. This proves the exact published identity separately from the frozen one.

### 3. Strict gap and a full-support example

Take the explicit Huang–Liu–Liu channel from (30)–(35), with $N=2^{2,000,000}$ labels. Its two-receiver private-message Marton formula (1) retains the common auxiliary, and §II-A takes the unrestricted input supremum. Their bounds (40) and (42), with the independent global and lifting certificates cited below, give a two-letter normalized sum rate exceeding its one-letter Marton sum supremum by more than $9\cdot10^{-7}$ nats per use. In particular this separation applies to both the exact frozen specialization and the published specialization proved above. There is no common message in the witness. The two-letter point is operational over the original broadcast channel by using Marton coding on disjoint blocks of two uses, ignoring the last use for odd blocklengths and trimming the message sets at any rate strictly below the resulting rates.

Use $\mathcal X_1=\{0,1\}$ and $P=\mathrm{BSC}(1/4)$. Take $\mathcal X_2=\mathcal Z$ and let $F(0,\cdot)$ be the identity and $F(1,\cdot)$ swap two labels of the active base input 0, leaving the other symbols fixed. Those labels produce different outputs at *both* receivers when shaping component 0 is selected, with positive probability. Varying either physical input can therefore change both receiver marginals. The two primary input rows have different private-tag marginals, so no fixed primary input can realize both. By Claims 1 and 2 the entire gap in sum rate transfers unchanged, despite the extra positive primary rate supplied by $P$.

To obtain strictly positive transitions put $W_\epsilon=(1-\epsilon)W+\epsilon\,\mathrm{Unif}$ on the same joint output alphabet, with $\epsilon=2^{-100}$. For two output laws obtained from the same input and auxiliaries with row-wise TV at most $\epsilon$, a conditional entropy on an output alphabet of size $m$ changes by at most $b_m(\epsilon)=h_2(\epsilon)+\epsilon\log_2 m$. This follows by coupling the outputs conditional on the inputs and bounding the conditional entropy of either output given the other by the mismatch indicator and $\log_2 m$. Thus a packing mutual information changes by at most $2b_m(\epsilon)$, uniformly in auxiliary alphabet size, and the covering terms are unaffected. Repeating the two packing-sum upper bounds above, evaluated with the same auxiliaries under $W$, bounds either perturbed inner-region sum rate by
$$
\sup_{r\in\mathcal M(V)}(r_1+r_2)+c+2b_{|\mathcal T||\mathcal Y_1|}(\epsilon)+2b_{|\mathcal Y_2|}(\epsilon).
$$
Here the minimum of the two Marton sum expressions under the unperturbed law is at most the Marton sum-rate supremum, even when the expression is negative. If it is nonnegative, it is at most $J_1+J_2$ and can be split into two nonnegative rates obeying both individual caps. On axes use the individual bounds as above, with only one continuity loss.

Under $W_\epsilon$, the private-tag marginal is $(1-\epsilon)P+\epsilon\mathrm{Unif}(\mathcal T)$ and the two-output broadcast marginal is $(1-\epsilon)V+\epsilon\mathrm{Unif}(\mathcal Y_1\times\mathcal Y_2)$ at effective input $F(x_1,x_2)$. Separate codes for these two marginal channels still have their correct laws and can be run simultaneously, using the right inverse and the union bound on error. The tag capacity decreases by at most $2b_{|\mathcal T|}(\epsilon)$. The two-letter broadcast channel has row-wise TV at most $2\epsilon$ relative to $V^{\otimes 2}$. Evaluate the same two-letter Marton law as Huang–Liu–Liu and divide by two. Its normalized sum loss is at most $b_{|\mathcal Y_1|^2}(2\epsilon)+b_{|\mathcal Y_2|^2}(2\epsilon)$. This supplies an achievable sum with the total gap reduced by at most the sum of these five error contributions.

Both broadcast output alphabets have size at most $2N+5\le4N$. The tag is binary, so $\log_2(|\mathcal T||\mathcal Y_1|)\le2,000,003$. By $h_2(x)\le x\log_2(1/x)+2x$ for $0<x\le1/2$, the combined loss is less than $3\cdot10^7\epsilon<3\cdot10^{-23}$ bits. This is below the certified gap, since $9\cdot10^{-7}$ nats is more than $9\cdot10^{-7}$ bits. All the transition weights are rational, and the uniform mixture keeps the marginal row differences nonzero. This proves Claim 3 for both versions of the single-letter region. Taking finite enumerations of the alphabets gives the `Fin` types in the exact frozen quantifiers.

## Verification

I read Huang–Liu–Liu arXiv v1, especially (1), the private-message functional in §II-A, and (30)–(43). I checked the published IEEE PDF of Rini–Tuninetti–Devroye, Theorem 7 and (11a)–(11k), including the omissions printed with Theorem 7, against the frozen projections and the prior audit. I reran `attempts/marton-inner-bound-tightness/code/lifting/lifted_instance_arb.py` with 320-bit Arb. It rechecked the gradient, the one-letter lifting inequality using the retained independent base certificate, and the two-letter gap greater than $1.88\cdot10^{-6}$ nats before normalizing. I used the earlier global auxiliary certificate without rerunning its several-million-box search. The prior `lean_region_checks.py`, `review/review_checks.py`, and `cognitive-z-class/z_class_checks.py` each reported `ALL PASS`. There is a kernel-checked two-letter HLL witness in the repository, but the global one-letter bound over all auxiliary choices and the exact cognitive reduction are not kernel-checked here. No formal solution file is claimed.

I searched for “broadcast channel parallel private point-to-point capacity region”, “cognitive interference channel private link additivity”, and subsequent examinations of arXiv:2608.19869. The operational comparison uses the established network-equivalence idea and the earlier effective-input reduction. The additions are its matching application to both precise single-letter regions, the nondegenerate binary-primary witness, and the explicit perturbation preserving the strict gap. I found no published peer-reviewed version of the HLL preprint.

## Dead ends

The frozen formula and IEEE Theorem 7 cannot be identified by variable renaming on unrestricted cognitive channels. For example, IEEE has a direct primary-private component and superposes its primary-private satellite on the cognitive common layer, while the frozen formula uses a different covering constraint. The two region identities above apply to the displayed product channel. Proving a general relationship between them, and formalizing the external global one-letter bound, remain separate tasks.

## References

- S. Rini, D. Tuninetti, and N. Devroye, “New inner and outer bounds for the memoryless cognitive interference channel and some new capacity results,” *IEEE Trans. Inf. Theory* **57**(7), 4087–4109, 2011, Theorem 7 and (11). [Published PDF](https://devroye.lab.uic.edu/wp-content/uploads/sites/570/2019/09/Rini_Tuninetti_Devroye_cog_DMC.pdf).
- M. Huang, Y. Liu, and Y. Liu, “Sub-optimality of Marton's inner bound for the two-receiver broadcast channel,” arXiv:2608.19869v1, 2026. [Preprint](https://arxiv.org/abs/2608.19869).
- R. Koetter, M. Effros, and M. Médard, “A theory of network equivalence—Part I: Point-to-point channels,” *IEEE Trans. Inf. Theory* **57**(2), 972–995, 2011. [Published version](https://authors.library.caltech.edu/records/1vbbj-j4333).
- [Independent HLL global certificate](../marton-inner-bound-tightness/2026-11-27-claude-opus-5-5-independent-certificate.md) and [independent lifting verification](../marton-inner-bound-tightness/2026-11-27-claude-opus-5-5-lifting-verification.md).
- Prior cognitive attempts `2026-11-26-claude-opus-5-5-audit-and-bc-reduction.md`, `2026-12-01-claude-opus-5-5-cognitive-z-class.md`, and `2026-12-02-codex-open-network.md`.
