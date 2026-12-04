---
problem: cognitive-interference-channel
date: 2026-12-03
attempter: codex-attack-network-review
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

A noisy orthogonal observation of the primary input at the cognitive receiver is exactly a rate budget of primary-message side information for an effective broadcast channel. For a more-capable effective broadcast channel, I give an exact single-letter cognitive capacity formula and explicit witnesses in both the frozen and published RTD regions. A two-input-bit example has a strict gain from the side information and falls outside the better-cognitive-decoding and cognitive semi-deterministic cases.

## Approach

The earlier full-disproof attempt uses a primary-input tag at the primary receiver, which carries independent primary information. Sending that tag to the cognitive receiver changes its role. I tried instead to make it carry a part of the primary message already needed on the effective broadcast link. The converse replaces a noisy tag by an arbitrary deterministic label. A dyadic selection of the label's fibers turns it into an independently uniform message part.

## Claims

Let $V(y_1,y_2|z)$ be any finite broadcast channel, $P(t|s)$ a finite DMC with capacity $c$, and each map $F(s,\cdot):\mathcal X_2\to\mathcal Z$ onto. Consider the cognitive channel
$$
W(y_1,(y_2,t)|s,x_2)=V(y_1,y_2|F(s,x_2))P(t|s).
\tag{1}
$$
Write $Z=F(S,X_2)$ for the effective input. The primary encoder controls $S$ and knows only the primary message.

1. **[proved]** The operational region of (1) is the projection of the operational region of $V$ with independent uniform messages $(M_a,M_b,M_2)$, where receiver 1 decodes $(M_a,M_b)$ and receiver 2 knows $M_a$ and decodes $M_2$. The projection gives total primary rate $R_1=R_a+R_b$ and takes $0\le R_a\le c$.
2. **[proved]** Suppose $Y_1$ is more capable than $Y_2$ on $V$. The operational capacity region in (1) is exactly the union over finite $U-Z-(Y_1,Y_2)$ of
   $$
   R_2\le I(U;Y_2),\quad
   R_1+R_2\le I(Z;Y_1),\quad
   R_1+R_2\le I(U;Y_2)+I(Z;Y_1|U)+c .
   \tag{2}
   $$
   All its points have witnesses in the closed frozen RTD-type region and the closed published RTD Theorem 7 region. Thus the latter equals capacity here. For the frozen region the proved inclusion is that it contains the entire capacity region.
3. **[proved]** Suppose $F(s,x_2)=s\oplus x_2$, $P=\mathrm{BSC}(1/4)$, $Y_1=Z$ and $Y_2=Z\oplus N$ under $V$ for $N\sim\operatorname{Bernoulli}(1/4)$. With the tag the rate pair $(h_2(1/4)+1/10,\,1-h_2(3/8))$ is achievable. Without the tag, the maximum primary rate at that same cognitive rate is $h_2(1/4)$.

## Details

### 1. From a tag to a uniform side-information message

For the forward code, send $M_a$ on $P$ to receiver 2, below rate $c$, and run the indicated code over $V$. The cognitive encoder knows the primary codeword, so it implements each effective input using the row right inverse. The two channel decoder error probabilities are unchanged when evaluated with the true tag message. The union bound combines them with tag decoding error. At the capacity of the tag, approach from below by trimming independent message sets with rate slack. If $c=0$, use a singleton $M_a$.

For the reverse comparison, the uniform channel simulation in [the earlier tagged-channel attempt](2026-12-03-codex-wave-cognitive.md), Claim 1, gives the following fact. For each $\delta>0$, a deterministic input word to $P^n$ can be simulated using shared randomness and an index of at most $2^{n(c+2\delta+o(1))}$ values, with $o(1)$ total variation uniformly over input words. Its proof uses an output law at the information radius of $P$, truncates each input word's likelihood ratio at $2^{n(c+\delta)}$, and uses independent shared proposals and the index of the first accepted proposal. The discarded mass tends uniformly to zero because the bounded log-likelihood terms have variance $O(n)$, and failure of all proposals has vanishing probability. In (1), conditional independence of $T^n$ and the effective broadcast outputs given the messages lets this replace the actual tag. Fix the global randomness to retain vanishing average joint error. The resulting index is a deterministic function of $M_1$ only, and receiver 2 can reconstruct the simulated tag from the index.

Take the primary messages with conditional average error at most twice the whole code's error, leaving at least half, with conditional error averaged over the uniform cognitive message. Group the nonempty fibers of the index among those primary messages by sizes in $[2^j,2^{j+1})$. Some size group contains at least a $1/(1+\lfloor\log_2|\mathcal M_1|\rfloor)$ fraction of the good messages. Truncate its fibers to the common size $2^j$, retaining at least half the messages in that group. The remaining messages are in bijection with a Cartesian product of the fiber index $M_a$ and the within-fiber index $M_b$. Thus they are independent uniform after restriction, receiver 2 only needs $M_a$, the joint error still tends to zero, and
$$
\begin{aligned}
\log_2|\mathcal M_a| &\le n(c+2\delta+o(1)),\\
\log_2|\mathcal M_a|+\log_2|\mathcal M_b|
&\ge\log_2|\mathcal M_1|-O(\log(n+1)).
\end{aligned}
$$

To obtain fixed rates with the frozen all-sufficiently-large-length convention, use any one of these selected finite blocks as a channel over repetitions. Generate independent outer random codebooks for its three input indices. Receiver 1 jointly decodes the first two codewords by the two-input multiple access packing bounds, treating the cognitive index as noise. Receiver 2 knows the first outer message and codebook, hence its first-index sequence, and uses conditional point-to-point decoding of the third index while treating the within-fiber index as noise. The random codebook argument uses the original finite-block independent uniform index law. Fano on that block gives $H(M_a,M_b|Y_1^n)=o(n)$ and $H(M_2|M_a,Y_2^n)=o(n)$ as the selected blocks improve. The multiple access individual and sum bounds therefore allow both primary components to approach their finite-block normalized log sizes, and the conditional point-to-point bound does the same for the third component. A union bound fixes deterministic outer codebooks. Padding handles all large total lengths for each fixed finite superchannel blocklength. Now take a convergent subsequence of rate splits and then let $\delta$ decrease to zero. This proves the reverse inclusion using the closed operational regions.

### 2. More-capable effective broadcast channels

Here is a direct converse for (2). In a code for (1), $T^n$ is independent of $M_2$, and it is independent of $(M_2,Y_2^n)$ conditional on $M_1$. The latter follows because $S^n$ is a function of $M_1$ and the channel factors as in (1). Therefore Fano gives, up to $o(n)$,
$$
n(R_1+R_2)\le I(M_1;Y_1^n)+I(M_2;Y_2^n|M_1)
\le I(Z^n;Y_1^n).
$$
In the last step use conditional more-capable tensorization to bound $I(M_2;Y_2^n|M_1)$ by $I(Z^n;Y_1^n|M_1)$. The tensorization follows by telescoping one marginal output coordinate at a time conditional on the other coordinates, applying the single-use comparison to each resulting input prior.

Also, with $D=(M_2,T^n)$, Fano gives $nR_2\le I(D;Y_2^n)+o(n)$. Since $I(M_1;T^n|M_2)=I(M_1;T^n)\le nc$, the primary Fano bound gives $n(R_1-c)\le I(Z^n;Y_1^n|D)+o(n)$. Define $U_i=(D,Y_2^{i-1},Y_{1,i+1}^n)$. The forward expansion for $I(D;Y_2^n)$ and backward expansion for $I(Z^n;Y_1^n|D)$ give, by the Csiszár sum identity,
$$
\begin{aligned}
nR_2&\le\sum_i I(U_i;Y_{2i})+o(n),\\
n(R_1+R_2-c)&\le\sum_i[I(U_i;Y_{2i})+I(Z_i;Y_{1i}|U_i)]+o(n).
\end{aligned}
$$
Specifically, the first expansion subtracts the cross sum of $I(Y_{1,i+1}^n;Y_{2i}|D,Y_2^{i-1})$, and the second adds exactly this sum with the two output roles interchanged. The total-rate bound is at most $\sum_i I(Z_i;Y_{1i})+o(n)$. Include the uniform time index in $U$ to keep all constraints under one law. Preserving the input law and the two conditional output entropies by Carathéodory bounds the alphabet of $U$ by $|\mathcal Z|+2$, so compactness gives (2). This also agrees with projecting the more-capable receiver-side-information capacity region of Asadi–Ong–Johnson, Theorem 5, taking their $R_3$ to be the primary part revealed at receiver 2.

For the inner regions, first adjust the cloud in (2). Put $A=I(U;Y_2)$, $C=I(Z;Y_1)$, $D_1=I(U;Y_1)$ and $B=C-D_1$. If $A>0$, independently erase $U$ with probability $1-R_2/A$, and call the resulting cloud $U'$. Its budgets are $I(U';Y_2)=R_2$ and $B'=I(Z;Y_1|U')=C-(R_2/A)D_1$. If $D_1\ge A$, then $B'\ge B+A-R_2$ and (2) gives $R_1\le B'+c$. If $D_1<A$, then $B'\ge C-R_2\ge R_1$. When $A=0$, use a constant cloud since $R_2=0$. In every case we can split $R_1=k+(R_1-k)$ with $k=[R_1-B']_+\le c$ and $R_1-k\le B'$, keeping $R_1+R_2\le C$.

In the frozen formula use $Q$ constant, choose $S=X_1$ independently of $(U',Z)$ with a capacity-achieving distribution on $P$, and put $U_0=S$, $U_{2c}=U'$, $U_{1p}=Z$, and $U_{2p}$ constant. Realize $Z$ with the right inverse. Set $R_{1c}=k$, $R_{1p}=R_1-k$, $R_{2c}=R_2$, and $R_{2p}=0$. The only nonzero binning rate required is $R'_{1p}=I(Z;U')$, equal to the packing bonus $\pi$ in the frozen audit's table. The three primary packing constraints become $R_1-k\le B'$, $R_1-k+R_2\le C$, and $R_1+R_2\le C$. The cognitive packing constraints are $0\le0$, $R_2\le I(U';Y_2)$, and $k+R_2\le c+I(U';Y_2)$. Conditional independence of the tag from the base channel given $S$, and the independently chosen $S$, give the last two right sides. All the inequalities hold.

In the published IEEE indexing, transmitter 2 is primary. Use $U_{2c}=X_2^{\rm IEEE}=S$, $U_{1c}=U'$, $U_{2pb}=Z$, and $U_{1pb}$ constant. Assign $R_{2c}=k$, $R_{2pb}=R_1-k$, $R_{1c}=R_2$, and the other rates and all binning rates zero. Here the primary satellite is generated atop the cognitive cloud. All three covering terms vanish. In (11d)–(11h), the primary receiver constraints reduce to $R_1+R_2\le C$, $R_1-k+R_2\le C$, or $R_1-k\le B'$ according to the conditioning. Constraints (11i)–(11k) give the same three cognitive inequalities as above. Thus the embedding satisfies even the constraints for which the published theorem allows omissions. Since the published region is achievable, this proves its equality with capacity on this subclass.

### 3. Exact check of the benefit

For the example, the tagged channel needs to transmit only $k=1/10$ primary bits per use in the tag. Take uniform $U'$ and effective $Z=U'\oplus E$ with $E\sim\operatorname{Bernoulli}(1/4)$ independent. This makes the private budget $B'=h_2(1/4)$ and the cognitive cloud budget $R_2=1-h_2(3/8)$. The primary total bound is satisfied because $h_2(3/8)-h_2(1/4)>1/10$. The tag has capacity $1-h_2(1/4)>1/10$. It suffices here that $h_2(3/8)>14/15$ and $h_2(1/4)<5/6$, verifiable by comparing integer powers.

With no tag, the effective broadcast channel is stochastically degraded. Its usual two-receiver capacity and Mrs. Gerber's lemma show that at $R_2=1-h_2(3/8)$ the maximum conditional entropy $H(Z|U)$ in superposition is $h_2(1/4)$. Indeed, $H(Y_2|U)\le h_2(3/8)$, and conditional Mrs. Gerber gives $H(Y_2|U)\ge h_2((1/4)\star h_2^{-1}(H(Z|U)))$, an increasing function of $H(Z|U)$. The symmetric cloud already used attains equality. For the cognitive channel with the tag, the cognitive receiver's output is stochastic at every input. Also the better-cognitive-decoding test fails by holding $S$ constant and taking uniform $Z$, for which the primary output is noiseless and the cognitive base output is a genuine BSC with an independent tag.

## Verification

The exact arithmetic conditions in the example are $8^{120}>2^{112}(3^3 5^5)^{15}$ and $4^{24}<2^{20}(3^3)^6$. The frozen and published substitutions use their separate strengths of covering and packing, and the published inclusion never drops any inequalities. I used the operational average joint-error criterion and the closed rate regions. No new formal resolution or externally verified arithmetic certificate is claimed.

## Dead ends

Giving the earlier tag to the cognitive receiver prevents the fiber argument from subtracting a rate from the primary rate and achieving a matching Minkowski lower bound. Keeping many fibers is what preserves the primary rate. I also tried to compare the frozen and published regions on arbitrary cognitive channels. Their different primary-satellite superposition structures prevent identifying the packing terms after a variable rename. The explicit embedding here uses a product effective-input model and gives no general inclusion between the two formulas. The prior Huang–Liu–Liu-based disproof requires a separate global broadcast certificate, and the class here does not replace it.

## Novelty check and references

- The [frozen region audit](2026-11-26-claude-opus-5-5-audit-and-bc-reduction.md) gives the constraint table and explains the difference from IEEE Theorem 7. The [cognitive Z attempt](2026-12-01-claude-opus-5-5-cognitive-z-class.md) treats primary observations independent of the cognitive input, whereas the example here has $Y_1=X_1\oplus X_2$. The [effective-input reduction](2026-12-02-codex-open-network.md) and [own-receiver tag reduction](2026-12-03-codex-wave-cognitive.md) give broadcast equivalences of different output structures.
- S. Rini, D. Tuninetti, and N. Devroye, [New Inner and Outer Bounds for the Memoryless Cognitive Interference Channel and Some New Capacity Results](https://devroye.lab.uic.edu/wp-content/uploads/sites/570/2019/09/Rini_Tuninetti_Devroye_cog_DMC.pdf), IEEE Trans. Inf. Theory, 2011, Theorem 7 and equations (11), (15), and (18). B. Asadi, L. Ong, and S. J. Johnson, [Leveraging Receiver Message Side Information in Two-Receiver Broadcast Channels](https://www.mdpi.com/1099-4300/19/4/138), 2017, Theorem 5, gives a matching more-capable result when the split side-information message is supplied a priori. A. Bracher and M. Wigger, [Feedback and Partial Message Side-Information on the Semideterministic Broadcast Channel](https://perso.telecom-paristech.fr/wigger/bracherwigger_IT2015.pdf), gives exact regions for other base channels with such a known message part. The reduction in Claim 1 transfers those results to this cognitive model.
- I searched for cognitive channels with an orthogonal link from the primary transmitter to the cognitive receiver, receiver message side information via a noisy link, and exact more-capable tagged cognitive regions. I did not find the deterministic-label to independent-message reduction for (1) or its explicit realization in both RTD formulations.
