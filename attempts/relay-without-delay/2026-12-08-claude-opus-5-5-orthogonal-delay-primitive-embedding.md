---
problem: relay-without-delay
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

Suppose the relay's transmission reaches the destination over an orthogonal component,
$W_2((y_D,y_R)\mid x,x_1,y_1)=P(y_D\mid x,y_1)\,V(y_R\mid x_1)$. Then the relay's timing does
not matter: the strictly causal, the without-delay and the unlimited-look-ahead capacities
coincide. A super-letter construction then embeds every discrete memoryless **primitive relay
channel** (Cover 1987) with noiseless link rate $R_0=\log_2(m)/L$ into the relay-without-delay
class exactly, with $C_{\rm RWD}=L\,C_P(R_0)$.

So the frozen computability `Statement` sits between two computability questions:
- it is implied by uniform computability of the capacity of factorized strictly causal relay
  channels (via the existing kernel-checked Shannon-strategy lift);
- it implies uniform computability of every rational primitive relay capacity $C_P(R_0)$ at
  rational $R_0$, including Cover's BSC primitive relay channel, whose capacity is open.

In particular, a computable single-letter formula for $C_{\rm RWD}$ would settle the
computability side of the primitive relay problem. The two real-analysis lemmas used in the
last step are Lean-checked.

## Approach

The 2026-12-03 attempt (Claim 3) showed that $C_{\rm RWD}$ is lower semicomputable. The
`Statement` is therefore equivalent to having a computable upper approximation, and nobody has
found one. Rather than attack that head-on, I asked which known open problems the `Statement`
already contains. Instantaneous relaying helps only through the *joint* dependence of the
destination output on the current relay symbol and the current source or relay-observation
symbols. If the relay's signal arrives on its own orthogonal component, the destination can
simply wait for it. That reduces the without-delay channel to the non-causal ("primitive")
relay channel, whose capacity is a classical open problem.

## Claims

Notation. Let $W_1(y_1\mid x)$ and $W_2(y\mid x,x_1,y_1)$ be finite. Three relay classes are
used:
- $C_{\rm sc}$: strictly causal, $x_{1,i}=f_i(y_1^{i-1})$;
- $C_{\rm RWD}$: without delay, $x_{1,i}=f_i(y_1^{i})$, as in the frozen model;
- $C_{\rm nc}$: unlimited look-ahead, $x_{1,i}=f_i(y_1^{n})$.

All relays are deterministic, the error criterion is average error, and achievability is in
the frozen form ("for all large $n$, $\lfloor 2^{nR}\rfloor$ messages").

The primitive relay channel $P(y_D,y_1\mid x)$ with link rate $R_0$ has relay index
$J=\phi(Y_1^n)\in[1:\lfloor 2^{nR_0}\rfloor]$ and decoder $g(Y_D^n,J)$, as in the frozen
`primitive-relay-channel-bsc` model and in Kim (2007). Its capacity is $C_P(R_0)$.

1. **[proved]** *(Orthogonal links make delay irrelevant.)* If
   $W_2((y_D,y_R)\mid x,x_1,y_1)=P(y_D\mid x,y_1)V(y_R\mid x_1)$, then
   $$C_{\rm sc}(W_1,W_2)=C_{\rm RWD}(W_1,W_2)=C_{\rm nc}(W_1,W_2).$$
   Without orthogonality this fails: El Gamal–Hassanpour–Mammen (2007), and the $W_{\rm CSI}$
   family in the earlier attempts here, have $C_{\rm RWD}>C_{\rm sc}$.

2. **[proved]** *(Exact embedding of the primitive relay channel.)* Take a primitive relay
   channel $P(y_D,y_1\mid x)$ and integers $L,m\ge1$. Define the factorized channel
   $\Gamma_{L,m}$ by:
   - $\mathcal X'=\mathcal X^L$, $\mathcal Y_1'=\mathcal Y_1^L$, $\mathcal X_1'=[m]$, and
     $\mathcal Y'=\mathcal Y_D^L\times[m]$;
   - $W_1'(y_1'\mid x')=\prod_l P_1(y_{1,l}\mid x_l)$, where $P_1$ is the $y_1$-marginal of
     $P$;
   - $W_2'((y_D',r)\mid x',a,y_1')=\prod_l P(y_{D,l}\mid x_l,y_{1,l})\cdot\mathbf 1\{r=a\}$.

   Then
   $$C_{\rm RWD}(\Gamma_{L,m})=L\cdot C_P\!\left(\tfrac{\log_2 m}{L}\right).$$
   Here $\Gamma_{L,m}$ is computable from $(P,L,m)$. It has rational entries when $P$ does.

3. **[proved]** *(The Statement implies primitive-relay computability.)* Suppose
   `InfoTheory.Problems.RelayWithoutDelay.Statement` holds. Then some algorithm, given a
   rational primitive relay channel $P$, a rational $R_0\ge0$ and $j\in\mathbb N$, outputs a
   rational within $2^{-j}$ of $C_P(R_0)$. The case $R_0=0$ is trivial:
   $C_P(0)=\max_{p(x)} I(X;Y_D)$ is computable. The modulus lemmas used for $R_0>0$ are
   Lean-checked; see Verification.

4. **[proved]** *(Sandwich.)* Write $\mathsf{Comp}(\mathcal F)$ for uniform computability of
   capacity, in the promise-gap threshold sense of the frozen statement, over rational members
   of a family $\mathcal F$. Then
   $$\mathsf{Comp}(\text{factorized strictly causal DM-RC})\ \Rightarrow\ \texttt{Statement}\
   \Rightarrow\ \mathsf{Comp}(\text{primitive DM relay channels at rational } R_0).$$
   Primitive relay channels are themselves factorized strictly causal relay channels, so both
   ends are computability questions about the classical relay channel. The `Statement` is
   neither easier than Cover's primitive-relay problem nor harder than the factorized classical
   relay problem.

5. **[proved]** *(Consequence for single-letter formulas.)* Suppose a single-letter expression
   $F(W_1,W_2)$ equals $C_{\rm RWD}$ on the class $\{\Gamma_{L,m}\}$. Then
   $F(\Gamma_{L,m})/L$ is a formula for the primitive relay capacity at every rate
   $\log_2(m)/L$, and by Claim 3 it determines $C_P(R_0)$ for every $R_0\ge 0$. The BSC
   instance is still open: the time-shared compress-and-forward candidate was disproved in
   `attempts/primitive-relay-channel-bsc/`, and no capacity formula is known. So a general
   single-letter characterization of the relay channel without delay is at least as hard as
   Cover's 1987 primitive relay problem. This is a hardness statement, not a disproof.

## Details

### 1. Proof of Claim 1

**Easy inclusions.** $C_{\rm sc}\le C_{\rm RWD}\le C_{\rm nc}$, because each relay class
contains the previous one and the code is reused verbatim.

**Main step: $C_{\rm nc}\le C_{\rm sc}$.** Fix $R<C_{\rm nc}$, an integer $B\ge1$ and
$\varepsilon>0$. Take a look-ahead code $(\mathrm{enc},(f_j)_{j\le n},g)$ of length $n$ with
$M=\lfloor 2^{nR}\rfloor$ messages and average error $\le\varepsilon/B$. Build a strictly
causal code of length $(B+1)n$ for messages $(m_1,\dots,m_B)$:

- **Source.** In block $b\in[1:B]$ it sends $\mathrm{enc}(m_b)$. In block $B+1$ it sends a
  fixed letter $x^\circ$.
- **Relay.** In block 1 it sends a fixed letter $a^\circ$. At time $j$ of block $b+1$, for
  $b\in[1:B]$, it sends $f_j(y_{1}[b])$, where $y_1[b]$ is its block-$b$ observation. Every
  such symbol depends only on strictly earlier observations, so the relay is strictly causal.
- **Destination.** It outputs $\hat m_b=g\big(y_D[b],\,y_R[b+1]\big)$ for $b\in[1:B]$.

The per-letter law factorizes as
$$W_1(y_{1,t}\mid x_t)\,P(y_{D,t}\mid x_t,y_{1,t})\,V(y_{R,t}\mid x_{1,t}).$$
So $(Y_1[b],Y_D[b])$ depends only on $X[b]=\mathrm{enc}(m_b)$, through the product kernel
$W_1P$. And $Y_R[b+1]$ depends only on $X_1[b+1]=f(Y_1[b])$, through $V^{\otimes n}$.
The triple $(m_b,Y_D[b],Y_R[b+1])$ therefore has exactly the law of $(m,Y_D^n,Y_R^n)$ under
the look-ahead code. The relay's actual transmissions inside block $b$ affect only $Y_R[b]$,
which decoder $b$ does not use. Hence for uniform independent messages
$\Pr(\hat m_b\ne m_b)\le\varepsilon/B$, and the union bound gives block error $\le\varepsilon$.

The message count is $M^B\ge 2^{nRB}(1-2^{-nR})^B$. The rate therefore tends to
$RB/(B+1)$ as $n\to\infty$, which approaches $R$ as $B\to\infty$.

**Frozen achievability form.** The frozen definition requires every large length, not just
multiples of $n(B+1)$. The usual padding argument handles this. Run the code of length
$(B+1)n\lfloor N/((B+1)n)\rfloor$ and fill the remaining fewer than $(B+1)n$ positions with
fixed letters. Any target rate $R'<RB/(B+1)$ is then met for all large $N$, because
$\lfloor 2^{NR'}\rfloor\le M^{B\lfloor N/((B+1)n)\rfloor}$ eventually. So every $R'<C_{\rm nc}$
is strictly-causally achievable. $\square$

The proof uses the orthogonal structure in exactly one place: decoder $b$ may read $Y_D$ from
block $b$ and $Y_R$ from block $b+1$, because the two components are generated by separate
kernels. When $Y$ depends jointly on $(x,x_1)$, the shift changes the joint law. This is why
El Gamal–Hassanpour–Mammen's Theorem 3, which says only relative path delays matter, does not
give Claim 1. In their single-symbol receiver model, the direct and relayed paths have relative
delays $(0,0)$ without delay and $(0,1)$ with strictly causal relaying.

### 2. Proof of Claim 2

**Factorized form.** Every joint $P(y_D,y_1\mid x)$ factors as $P_1(y_1\mid x)P(y_D\mid x,y_1)$.
Where $P_1(y_1\mid x)=0$, any row may be used; the script uses the uniform row. Thus
$\Gamma_{L,m}$ is a factorized relay channel. Its relay link is orthogonal and noiseless with
$m$ letters per super-letter. Claim 1 gives $C_{\rm RWD}(\Gamma)=C_{\rm nc}(\Gamma)$.

**Codes correspond exactly.** A look-ahead code on $\Gamma$ of length $N$ consists of:
- a source codebook in $(\mathcal X^L)^N=\mathcal X^{NL}$;
- relay maps $Y_1^{NL}\mapsto (a_1,\dots,a_N)\in[m]^N$;
- a decoder of $(Y_D^{NL},a^N)$.

Because $r=a$ noiselessly, this is exactly a primitive relay code of length $n=NL$ with index
set $[m]^N$, of size $m^N=2^{n\log_2(m)/L}=\lfloor 2^{nR_0}\rfloor$ for $R_0=\log_2(m)/L$. The
correspondence also runs the other way, the joint laws coincide, and so do the error
probabilities. A rate $R'$ per super-letter is the rate $R'/L$ per primitive use.

**Lengths.**
- *Primitive to $\Gamma$.* Restricting a primitive code family to lengths $n=NL$ gives
  $\Gamma$-codes for every $N$ with $\lfloor 2^{N(LR)}\rfloor$ messages, as required.
- *$\Gamma$ to primitive.* Use the $\Gamma$-code of length $\lfloor n/L\rfloor$ and pad. The
  index set needs $m^{\lfloor n/L\rfloor}\le 2^{nR_0}$ indices, hence
  $\le\lfloor 2^{nR_0}\rfloor$. Any primitive rate below $R'/L$ is then met at every large $n$.

Therefore $C_{\rm nc}(\Gamma)=L\,C_P(\log_2(m)/L)$. $\square$

### 3. Proof of Claim 3

**Approximating $C_P(r)$ when $r=\log_2(m)/L$.** By Claim 2, a threshold query
"$C_P(r)\lessgtr t$ with gap $\delta$" is the query "$C_{\rm RWD}(\Gamma_{L,m})\lessgtr Lt$
with gap $L\delta$". The Statement's machine answers it after rationalizing the gap downward.
The grid-search argument of 2026-12-03 Claim 3 turns such a promise-gap oracle into an
approximation algorithm: query a rational mesh and take the first `true` answer.

**General rational $R_0>0$.** Three facts are needed.
- **(i) Concavity and monotonicity.** $C_P(\cdot)$ is nondecreasing and concave on
  $[0,\infty)$. Monotonicity holds because a larger index set contains the smaller one.
  Concavity follows by time-sharing two codes: a fraction $\lambda$ of the block at link rate
  $a$ and the rest at rate $b$ uses $\le 2^{\lambda na}\cdot2^{(1-\lambda)nb}$ indices.
- **(ii) Bounds.** $0\le C_P\le\log_2|\mathcal X|$.
- **(iii) Modulus.** For $0<a\le b$, $0\le C_P(b)-C_P(a)\le (b-a)\log_2|\mathcal X|/a$. This is
  Lean lemma `concave_increment_le`.

Now choose $L$ with $LR_0\ge1$ and set $m=\lfloor 2^{LR_0}\rfloor$. For rational $R_0=p/q$ this
is exact integer arithmetic: $m$ is the largest integer with $m^q\le 2^{Lp}$. Then
$a_L=\log_2(m)/L\in(R_0-1/L,R_0]$, which is Lean lemma `floor_pow_log_approx`. Combining with
(iii) at $(a,b)=(a_L,R_0)$:
$$|C_P(R_0)-C_P(a_L)|\le \frac{\log_2|\mathcal X|}{L\,a_L}\le\frac{\log_2|\mathcal X|}{L(R_0-1/L)}.$$
Choose $L$ so that this bound is below $2^{-j-1}$, then approximate $C_P(a_L)$ to $2^{-j-1}$.
$\square$

### 4. Proof of Claim 4

**Left implication.** For rational $(W_1,W_2)$, $C_{\rm RWD}(W_1,W_2)=C_{\rm sc}(\mathrm{Lift})$.
Here $\mathrm{Lift}$ is the strictly causal channel with relay alphabet
$\mathcal X_1^{\mathcal Y_1}$ and law $W_1(y_1\mid x)\,W_2(y\mid x,t(y_1),y_1)$. This is
`rwdCapacity_eq_strategyLift`, kernel-checked in
`lean/InfoTheory/Solutions/RelayWithoutDelaySupport/ShannonStrategyLift.lean`. The map to
$\mathrm{Lift}$ is computable and preserves rationality. $\mathrm{Lift}$ is factorized, since
its relay observation does not depend on $t$.

**Right implication.** This is Claim 3. $\square$

### 5. Proof of Claim 5

Claim 5 follows directly from Claims 2 and 3.

## Verification

- **Lean (two lemmas used in Claim 3).**
  `lean/InfoTheory/PaperProofs/RelayWithoutDelayPrimitiveEmbedding.lean`, namespace
  `InfoTheory.PaperProofs.RelayWithoutDelayPrimitiveEmbedding`.
  - `concave_increment_le` is the concavity modulus in Claim 3(iii).
  - `floor_pow_log_approx` gives $\log_2\lfloor 2^{LR}\rfloor/L\in(R-1/L,R]$ for $LR\ge1$.
  - `lake build InfoTheory.PaperProofs.RelayWithoutDelayPrimitiveEmbedding` succeeds, and
    `lake env leanchecker` on the module exits 0.
  - A `run_cmd` guard checks that both theorems depend only on `propext`, `Classical.choice`
    and `Quot.sound`. There is no `sorry` and no `native_decide`.
- **Not formalized.** The operational coding arguments of Claims 1 and 2 (block shifting and
  code correspondence) are hand proofs. Formalizing Claim 1 against the frozen `rwdAvgError`
  would need a block-concatenation and padding library that the repository does not have yet.
- **Exact check of the embedding map.** `code/primitive_embedding.py` (output in
  `code/primitive_embedding.log`) builds $\Gamma_{L,m}$ from a rational $P$. It checks in
  exact `Fraction` arithmetic that every row of $W_1'$ and $W_2'$ sums to one, and that the
  induced law of $(Y_D',Y_1')$ given $x'$ is $P^{\otimes L}$, for every relay symbol. The run
  uses the BSC primitive relay with $p=1/10$, $L=2$, $m=2$, so $R_0=1/2$. It also emits the
  integer weights of the frozen `dmcOfWeights` encoding. It computes no capacities.
- **Hand checks.** I re-derived the law-identity step of Claim 1 under the factorization. The
  relay's in-block transmissions influence only $Y_R$ of the same block, which no decoder pairs
  with that block's $Y_D$. I also re-derived the length bookkeeping in Claims 1 and 2 against
  the frozen achievability definition (`Nat.max 1 ⌊2^{nR}⌋` messages for all large $n$).

## Dead ends

- **Embedding the general strictly causal relay channel into the without-delay class.** I
  wanted a converse to Claim 4's left implication, $\texttt{Statement}\Rightarrow
  \mathsf{Comp}(\text{all factorized DM-RC})$, and tried two constructions.
  - *Super-letters.* Grouping uses into super-letters gives the relay look-ahead *inside* each
    super-letter. This is harmless only when the relay's signal is orthogonal, which is
    Claim 2's case.
  - *One-time pads.* Making the current relay observation useless at the current time needs a
    key that reaches the relay later. A memoryless channel cannot deliver a time-shifted key,
    and the source does not know the relay's noise.

  Both fail. I do not know whether the general strictly causal factorized class reduces to the
  without-delay class. The two ends of Claim 4 remain distinct.
- **Noisy orthogonal links.** Claim 1 holds for any DMC link $V$. Turning a noisy link of
  capacity $C(V)$ into a bit pipe of rate $C(V)$, so as to reach arbitrary real $R_0$ directly,
  needs a network-equivalence theorem (Koetter–Effros–Médard). I avoided it by using noiseless
  $m$-ary links on $L$-letter super-letters together with the concavity modulus.
- **Upper semicomputability.** The real obstacle to the `Statement` is still a computable
  rate of convergence for $C_n/n\uparrow C_{\rm RWD}$, as recorded in 2026-12-03 Claim 3. By
  Claim 3 here, any such rate would also give one for the primitive relay channel. I found no
  multi-letter converse sequence converging from above even for the primitive BSC case. That is
  evidence that the obstruction is the classical one, not something special to the zero-delay
  model.

## Novelty check

**Sources read.**
- El Gamal–Hassanpour–Mammen, *Relay networks with delays*, IEEE T-IT 53(10), 2007 (published
  version, author-hosted PDF). I read the definitions of relay with delay, relay with unlimited
  look-ahead and relay without delay, Theorem 3 with Examples 4–8, and the conclusion's open
  questions. Their Theorem 3 compares networks with equal *relative* path delays and a
  single-symbol receiver. It does not cover the orthogonal-component case of Claim 1, where
  the relative delays differ.
- Kim, *Coding techniques for primitive relay channels* (Allerton 2007), as recalled from El
  Gamal–Kim (2011). This source defines the primitive relay with a look-ahead (block) relay map
  and so implicitly treats relay timing as irrelevant when the link is orthogonal.
- Earlier attempts in this folder:
  - `2026-12-03-codex-attack-relay-delay.md`: Claim 3, lower semicomputability;
  - `2026-12-02-codex-open-network.md`: continuity in $W_2$;
  - `2026-12-02-gemini-4-neon-…md` and `2026-12-02-claude-audit.md`: the $W_{\rm CSI}$
    separations;
  - `2026-12-06-claude-opus-5-5-review-csi-exact.md`.
- The `primitive-relay-channel-bsc` problem file and its attempts list.

**Searches** (2026-12-08):
- "relay without delay instantaneous relay capacity 2024 2025";
- "primitive relay channel" together with "without delay", "instantaneous relay" or
  "lookahead".

These found no post-2011 relay-without-delay capacity result for DM channels beyond
Chang–Chung (interference relay without delay, 2011). They also found no statement that the
relay-without-delay class contains the primitive relay channel, or of the sandwich in Claim 4.

**Assessment.** Claim 1 is elementary, and I expect experts would regard it as folklore. To my
knowledge, Claims 2–4 are not recorded: the exact embedding with the rate identity
$C_{\rm RWD}(\Gamma_{L,m})=L\,C_P(\log_2 m/L)$ and the computability sandwich of the frozen
statement.

## References

- A. El Gamal, N. Hassanpour, J. Mammen, "Relay networks with delays," *IEEE Trans. Inf.
  Theory*, 53(10):3413–3431, 2007. Theorem 3 and Examples 4–8 were read.
- T. M. Cover, "The capacity of the relay channel," in *Open Problems in Communication and
  Computation*, Springer, 1987, pp. 72–73. This is the primitive relay problem.
- Y.-H. Kim, "Coding techniques for primitive relay channels," *Proc. Allerton*, 2007.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011,
  Ch. 16.
- R. Koetter, M. Effros, M. Médard, "A theory of network equivalence — Part I: point-to-point
  channels," *IEEE Trans. Inf. Theory*, 57(2):972–995, 2011. This is the route avoided above.
- Prior attempts: all five files in `attempts/relay-without-delay/` (2026-12-02 ×3, 12-03,
  12-06) and `attempts/primitive-relay-channel-bsc/`.
- Lean: `lean/InfoTheory/Solutions/RelayWithoutDelaySupport/ShannonStrategyLift.lean`
  (`rwdCapacity_eq_strategyLift`) and
  `lean/InfoTheory/PaperProofs/RelayWithoutDelayPrimitiveEmbedding.lean` (this attempt).
