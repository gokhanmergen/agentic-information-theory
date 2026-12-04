---
problem: noisy-interactive-communication-rate
date: 2026-12-03
attempter: codex-attack-noisy-interactive
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

In the frozen listening model, the maximum reverse rate near the one-way capacity corner has an explicit first term as both the noise and the forward rate deficit go to zero. The leading reverse rate is attained by independent signaling, even though the converse allows arbitrary adaptive actions. Separately, the exact universal rate for collections of independent fixed-length alternating components equals twice the underlying two-way symmetric exchange capacity. The unrestricted single-transcript question stays open.

## Approach

A direct reduction to ordinary noisy interactive coding discards information from both-listen rounds. A direct exchange converse gives an upper bound above one when noise is small. I instead quantified how much reverse information can accompany nearly full forward transmission, and tested when exchange capacity can actually be used to process interacting components. The first proof constructs an augmented transcript that keeps the messages conditionally independent without giving the reverse receiver extra observations.

## Claims

1. **[proved]** Let $C_\epsilon=1-h_2(\epsilon)$, $0\le\epsilon<1/2$, and write $\mathcal F_\epsilon(d)$ for the supremum reverse rate at forward rate at least $C_\epsilon-d$ of the frozen two-way action channel, for $0<d<C_\epsilon/2$. Define $f_\epsilon(t)=h_2(\epsilon+(1-2\epsilon)t)-h_2(\epsilon)$. There is an absolute $K$ for which
   \[
    \tfrac12 f_\epsilon(d/C_\epsilon)
    \le\mathcal F_\epsilon(d)
    \le\tfrac12 f_\epsilon(d/C_\epsilon)
       +K\sqrt{(h_2(\epsilon)+d)d/C_\epsilon}.
   \]
   Thus as $d\to0$ with $\epsilon=O(d)$, the reverse boundary is $(1/2+o(1))d\log_2(1/d)$.
2. **[proved]** Fix an even depth $2l\ge2$. Restrict the input protocols to concatenations of arbitrarily many separately evaluable alternating components of depth $2l$. Each party may have an arbitrary private input to each component, and a component's transcript depends only on the two inputs for that component. Keep the same worst-case simulation error criterion. The capacity of this class equals $2C_{\rm sym}^{\rm act}(\epsilon)$, where $C_{\rm sym}^{\rm act}(\epsilon)$ is the symmetric ordinary independent-message exchange capacity of the frozen action channel. In particular the class can be simulated at a rate strictly above one for all sufficiently small noise levels.

## Details

### 1. An augmented transcript for the corner converse

As in the two earlier attempts, replace any transmit-zero action by listening and discarding the observation. Call the remaining actions input zero for listen and input one for send-one. Let $X_i$ be Alice's action and $B_i$ Bob's. While Alice listens she receives $B_i\oplus E_i$. While Bob listens he receives $X_i\oplus E_i$, with the same fresh noise $E_i$ on both sides. Let Alice be the forward transmitter and Bob the reverse transmitter.

It is useful to construct the noise in each slot as $E_i=E_i^{X_i}$, where $(E_i^0)$ and $(E_i^1)$ are independent iid Bernoulli-$\epsilon$ sequences. Selecting a noise source by the causal input preserves the law of the original fresh noise. Take $S$ as the public seed (constant for deterministic codes). Define an auxiliary common transcript prefix $U_i$ by revealing $S$, and for every previous time $j<i$ revealing $X_j$ and, only when $X_j=0$, the symbol $Z_j=B_j\oplus E_j^0$. Alice already knows this transcript from her own message, seed and true view. Bob could reconstruct his original observations given his message, $U_i$ and the vector $E^1$. When he listened in a previous slot, the output was $Z_j$ if $X_j=0$ and $1\oplus E_j^1$ otherwise. His action can consequently be computed from these variables by replay.

Conditional on $U_i$, the variables $M_A$ and $(M_B,E^1)$ are independent. To verify this, fix a transcript. The likelihood of each revealed $X_j$ supplies an indicator involving only Alice's message and the fixed previous transcript. The likelihood of each revealed $Z_j$ is a BSC transition from Bob's action, which depends only on his message, $E^1$ and the fixed previous transcript. The unrevealed noise samples are integrated out. The product over times factors in the two private variables, and their prior is product. At a given state let
$a=\Pr(X_i=0\mid U_i)$ and $t=\Pr(B_i=1\mid U_i)$. This proves conditional product input laws, with no assumption of an independent input policy.

For the reverse direction, Alice's full view is accounted for by her message and the final augmented transcript. Fano and the sequential expansion bound the gain at each time by $\mathbb E[a f_\epsilon(t)]$. Her own choice $X_i$ gives no gain conditional on her message and the transcript. If she listens, conditional productness bounds the output entropy by $h_2(\epsilon+(1-2\epsilon)t)$ at that state. Its entropy given both messages and the history is at least $h_2(\epsilon)$, by further conditioning on $E^1$, since the newly used $E_i^0$ is still fresh.

For the forward direction, Bob can be given $E^1$ and the entire augmented transcript in the converse. $E^1$ is independent of Alice's message at the start. Given Bob's message, $E^1$, and the previous transcript, a revealed $Z_i$ depends only on Bob's action and fresh noise when Alice listens. The only forward information at that time comes from the revealed $X_i$, of entropy $\mathbb E h_2(a)$. Independently, the ungenied forward bound is $(1-\mathbb Et)C_\epsilon$ since each slot where Bob listens is one BSC observation and other slots carry no observation for him. In this ungenied calculation no future samples of $E^1$ are revealed. Take expectations over the uniform time index to obtain
\[
 R_{\rm rev}\le \mathbb E[a f_\epsilon(t)],\qquad
 R_{\rm fwd}\le \min\{\mathbb E h_2(a),(1-\mathbb Et)C_\epsilon\}
\]
in the limit of vanishing error. All estimates below also hold with the vanishing finite-code Fano slack.

If $R_{\rm fwd}\ge C_\epsilon-d$, then $\mathbb Et\le d/C_\epsilon$ and $\mathbb E(a-1/2)^2\le (\ln 2)(h_2(\epsilon)+d)/2$ by the binary entropy deficit inequality. Concavity and monotonicity of $f_\epsilon$ up to $1/2$ bound $\mathbb E f_\epsilon(t)$ by $f_\epsilon(d/C_\epsilon)$. Also $0\le f_\epsilon(t)\le h_2(t)$, since $f_\epsilon(t)$ is the mutual information of a Bernoulli-$t$ bit through the BSC. The bound $h_2(t)^2\le K_0t$ on $[0,1]$, followed by Cauchy–Schwarz, controls the covariance with $a-1/2$. These give the upper bound of Claim 1.

For the lower bound use independent fair actions for Alice and take Bob's transmit-one probability $d/C_\epsilon$. Shannon's two-way random-coding inner bound gives the forward and reverse rates $(1-d/C_\epsilon)C_\epsilon$ and $\tfrac12f_\epsilon(d/C_\epsilon)$. The common noise across receivers in both-listen slots does not enter the individual conditional mutual informations or the union bound on the two decoding errors. Boundary rates are interpreted in the closure. When $\epsilon=O(d)$ and $d\to0$, $d/C_\epsilon\sim d$ and
$f_\epsilon(d/C_\epsilon)\sim d\log_2(1/d)$, by integrating $h_2'$ over the increment $(1-2\epsilon)d/C_\epsilon$. In that regime the covariance bound is $O(d\sqrt{\log(1/d)})$, proving the asserted asymptotic.

### 2. Pipeline independent interactive components

Write $C_{\rm sym}^{\rm act}(\epsilon)$ for the supremum rate achievable separately in both directions with independent uniform messages, a fixed number of channel uses, and average error tending to zero. Any such exchange code can be used with uniformly small error on every pair of bit strings in the same message alphabets by applying independent public uniform masks before encoding and removing them after decoding. The masks and any other shared seed take finitely many values. This guarantees the exchange error even conditioned on previous successful macro-rounds when fresh masks are used. Restriction and padding allow any smaller exchange rate using all sufficiently large block lengths.

Partition $Gm$ input components into $G$ groups of $m$ components. Group $g$ begins at macro-time $g$ and executes one of its $2l$ ideal rounds in each subsequent macro-time. In any macro-time, at most $l$ groups have Alice as speaker and at most $l$ have Bob, because starts are staggered and speaker parity alternates. Each side collects the current outgoing bits of its groups in one string of length $lm$, using dummy bits for absent groups, and the two strings are delivered by one two-way exchange code. All bits required to compute them were obtained at earlier macro-times within the same component. There are $G+2l-1$ macro-times. The simulation error is at most their count times the maximal masked-code error, by conditioning on success up to the previous macro-time. The original transcript is assembled in its original order from the separately simulated components.

For fixed $G,l$, let $m$ tend to infinity and use any exchange rate below $C_{\rm sym}^{\rm act}(\epsilon)$, then take $G$ large relative to $l$. This gives every simulation rate below $2C_{\rm sym}^{\rm act}(\epsilon)$. If the number of components is not divisible by $G$, the last fewer than $G$ components can be sent with a fixed finite repetition scheme using an arbitrarily small part of the target error. Its cost is bounded for fixed $G,l,\epsilon$ and target error. This gives the required all-large-length convention.

For the converse, the component class contains the task in which each side sends $l$ private independent bits per component without any dependency. A universal simulator therefore gives an exchange code of half the simulation rate. Fixing the seed under independent uniform inputs produces the needed average-error code, and monotone padding in the number of components supplies codes at all sufficiently large physical blocklengths. This is the same exchange restriction as in the December 2 attempt. Finally the product action law with both listening probabilities $2/3$ gives symmetric rate $(2/3)h_2(1/3)>1/2$ at zero noise. By continuity its rate remains above $1/2$ for small positive $\epsilon$. This proves Claim 2.

## Verification

The auxiliary transcript argument treats send-one observations and both-listen observations separately and preserves their shared noise. The slot where Alice sends is the only use of the extra private noise vector in the proof. Nothing in either construction changes the frozen error distribution. The pipeline uses truly independent dependencies between component tasks, and makes no throughput claim for a single long alternating transcript. No Lean proof of the frozen statement is claimed.

## Dead ends

Trying to pipeline opposite directions inside one arbitrary transcript fails because the next bit may depend on an as-yet-undecoded bit of the same component. The augmented transcript proves a corner tradeoff for exchanging private data, including a precise small-noise scale for reverse information. It does not provide a way to deliver arbitrary interactive resynchronization messages without disturbing live protocol bits. I found no proof of the unrestricted Shannon-scaling statement.

## Novelty check and references

- Prior attempts [2026-11-28-claude-opus-5-5-second-opinion.md](2026-11-28-claude-opus-5-5-second-opinion.md) and [2026-12-02-codex-open-network.md](2026-12-02-codex-open-network.md) isolate the action semantics and exchange converse. The separate [noiseless multiplying-channel corner attempt](../binary-multiplier-two-way-channel/2026-12-03-codex-attack-binary-multiplier.md) uses one input history at zero noise. The fresh-noise decomposition above preserves the noisy channel's product-state argument.
- C. E. Shannon, [Two-way communication channels](https://digicoll.lib.berkeley.edu/record/112910/files/math_s4_v1_article-31.pdf), 1961, for the product-input achievable region.
- G. Kol and R. Raz, [Interactive channel capacity](https://www.wisdom.weizmann.ac.il/~ranraz/publications/PInteractiveCapacity.pdf), STOC 2013, and B. Haeupler, [Interactive Coding Capacity Revisited](https://arxiv.org/abs/1408.1467v2), FOCS 2014, for the separate physical models.
- Searches on December 3 for noisy binary multiplying channel, asymmetric low-noise corner, and parallel simulation of independent interactive protocols found no explicit statement of the noisy shared-error corner estimate or a matching exchange capacity formula for the independent component class.
