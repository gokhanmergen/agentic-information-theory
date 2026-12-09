---
problem: dmbc-with-feedback
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

Two findings.

1. **Literature correction.** The "exact feedback capacity of the two-user BEBC" credited to
   Georgiadis–Tassiulas and Wang holds for the BEBC in which **both receivers know all erasure
   events**. Wu–Wigger say so explicitly. For the *plain* binary-input BEBC, where each receiver
   sees only its own output, those papers give an outer bound, not the capacity. With equal
   erasure probabilities, no source I read shows any feedback sum-rate gain. So the plain
   symmetric BEBC has the same status as the symmetric BSC($p$)/BSC($p$) case. Two earlier
   attempt files cite the value $3/5$ (at $\varepsilon=1/2$) as a known capacity of the plain
   channel; I added dated corrections to both.
2. **A one-round retransmission figure of merit that separates the two models.** The family is
   two TDMA phases followed by one common side-information update $S$, any single-letter
   function. It beats TDMA iff $F(S)>0$ for an explicit entropy functional $F$. Exhaustive-move
   hill climbing finds:
   - erasure-informed BEBC: $\max F=2\varepsilon(1-\varepsilon)>0$, which reproduces about
     99.6% of the Georgiadis–Tassiulas sum at $\varepsilon=1/2$ (0.5976 vs 0.6);
   - plain BEBC and symmetric BSC: $\max F=0$, attained by $S=\text{const}$, $S=X$ and
     $S=(X,X')$.

   So the known BEBC gain comes from the receivers knowing each other's erasures, which the
   plain channel does not give them for free.

The frozen `Statement` (computability of $C_{\rm FB,sum}$) is not touched.

## Approach

The strongest open concrete thread in the earlier attempts is whether feedback raises the
sum-rate of a *symmetric* non-degraded binary BC. See Claim 8 of
`2026-12-02-claude-opus-5-5-left-ce-and-bsc-window.md` and
`2026-12-06-claude-opus-5-5-bsc-feedback-literature.md`. The BEBC with equal erasures was
treated there as the solved "sanity" case with a known gain. I tried to transfer its mechanism
(XOR of overheard packets) to the BSC.

To do that I set up the simplest family that contains that mechanism:
- phase 1 sends uncoded/coded uniform bits for user 1;
- phase 2 does the same for user 2;
- phase 3 sends one common update $S$, decoded by each receiver with its own outputs as side
  information.

Checking that family on the BEC first showed that the mechanism needs erasure-state knowledge
at the receivers. That led to re-reading the primary sources.

## Claims

Notation: $K_1=(Y_1,Y_1')$ and $K_2=(Y_2,Y_2')$ are receiver $i$'s outputs in phases 1 and 2.
$X,X'$ are the phase-1/phase-2 inputs, i.i.d. uniform. $C$ is the common point-to-point
capacity ($1-h(p)$ or $1-\varepsilon$). Define
$$F_1=H(S|K_1)-2H(S|K_1,X),\qquad F_2=H(S|K_2)-2H(S|K_2,X'),\qquad F=F_1+F_2 .$$

1. **[proved, from cited text]** Wu–Wigger (arXiv:1401.6219, p. 2 and §X) state that the
   capacity-achieving scheme of Wang / Georgiadis–Tassiulas is "for the two-user BEBC where both
   receivers know all erasure events". They state their own strict-improvement results for the
   BEBC and BSBC only with *unequal* erasure or crossover probabilities. Venkataramanan–Pradhan
   (arXiv:1105.2311, §I) attribute the BSBC feedback gain to Kramer. A prior attempt checked
   Kramer's example and found crossovers 0.15 and 0.20, i.e. unequal. In the sources I read, the
   feedback sum-capacity of the plain BEBC with equal erasure probability $\varepsilon$ is
   therefore not established, and neither is the existence of a gain.
2. **[proved]** (Sandwich for the plain symmetric BEBC.)
   $$1-\varepsilon\le C^{\rm plain}_{\rm FB,sum}(\varepsilon)\le \frac{2(1-\varepsilon^2)}{2+\varepsilon}.$$
   The upper bound is the sum-capacity of the erasure-informed BEBC, as a consequence of the
   Georgiadis–Tassiulas/Wang region $R_1/(1-\varepsilon)+R_2/(1-\varepsilon^2)\le1$ and its
   mirror image.
3. **[sketch]** (One-round scheme.) For any finite conditional law $P_{S|X,X',N}$, where $N$ is
   the per-letter noise/erasure 4-tuple, define $I_1=I(X;S|K_1)$, $I_2=I(X';S|K_2)$ and
   $H_i=H(S|K_i)$. After symmetrising by time-sharing $S$ with its receiver-swapped copy, the
   sum rate
   $$\frac{2\,(C+\bar I)}{2+\bar H/C},\qquad \bar I=\tfrac{I_1+I_2}{2},\ \bar H=\tfrac{H_1+H_2}{2},$$
   is achievable with feedback. It exceeds $C$ iff $F>0$.
4. **[proved]** Two explicit plain-BEBC updates give no gain, for every $\varepsilon\in(0,1)$:
   - (a) the XOR of all index-aligned pairs, $S=X\oplus X'$, has $F_i=-\varepsilon^2<0$;
   - (b) the XOR restricted to "useful" pairs (receiver 1 lost $X$ but receiver 2 got it, and
     vice versa), with the useful-pattern announced to both receivers by Slepian–Wolf coding,
     gains only if $x>h_2(x)$ for $x=\varepsilon(1-\varepsilon)\le1/4$. That never holds.
5. **[heuristic / numerical]** Over all deterministic $S$ with $|\mathcal S|\le4$
   (first-improvement hill climbing, 40 restarts per case):
   - plain BEBC ($\varepsilon=0.2,0.5,0.8$) and symmetric BSC ($p=0.05,0.1,0.25$): best
     $F=0.000000$;
   - erasure-informed BEBC: best $F=0.32,0.50,0.32$ $=2\varepsilon(1-\varepsilon)$.

   At $\varepsilon=1/2$ the informed optimiser's update gives sum rate $0.59756$, against the
   exact capacity $0.6$.
6. **[conjectural]** For the plain symmetric BEBC and the symmetric BSC, $F(S)\le0$ for every
   single-letter $S$. In words, one-round, index-aligned retransmission cannot beat TDMA. This
   would not settle whether $C_{\rm FB,sum}$ exceeds $C$: multi-round schemes, multi-letter
   updates and Marton/superposition phases are outside the family.

## Details

**§1.** Quotations from `arXiv:1401.6219v?` (PDF fetched 2026-12-08, text via `pdftotext`):
- p. 2, Introduction: "...improve over the Shayevitz-Wigger scheme ... that subsumes the
  capacity-achieving scheme by Wang [20] or by Georgiadis & Tassiulas [21] for the two-user
  BEBC where both receivers know all erasure events."
- §X: "the capacity-achieving scheme for the two-user BEC-BC when both receivers are informed of
  all erasure events [20], [21] is a special case of the Shayevitz-Wigger scheme".
- The class list in the Introduction covers "the BSBC and the binary erasure BC (BEBC) with
  unequal cross-over probabilities or unequal erasure probabilities".

VP §I: "...was obtained by Kramer [7]; using this characterization, it was shown that rates
strictly outside the no-feedback capacity region could be achieved for the binary symmetric BC
with noiseless feedback." Kramer's parameters (0.15, 0.20) were read by the 2026-12-03
codex-attack attempt. I did not re-read Kramer's paper.

**§2.** Lower bound: feedback can be ignored, and without feedback the plain symmetric BEBC has
identical marginals, so its region is $R_1+R_2\le1-\varepsilon$.

Upper bound:
- Give receiver $i$ additionally the other receiver's erasure flag. This is a DMBC with outputs
  $(Y_1,E_2)$ and $(Y_2,E_1)$; it is the erasure-informed BEBC.
- Feedback of the enlarged outputs carries no more than the transmitter can compute from the
  original feedback.
- Every feedback code for the plain channel is a feedback code for the informed channel, so
  the plain region is contained in the informed region.

For the informed region I take the Georgiadis–Tassiulas/Wang result as stated (Claim 1), i.e.
$R_1/(1-\varepsilon)+R_2/(1-\varepsilon^2)\le 1$ together with its mirror image. Both constraints
are tight at the symmetric point:
- the symmetric point $R=(1-\varepsilon^2)/(2+\varepsilon)$ gives sum
  $2(1-\varepsilon^2)/(2+\varepsilon)$;
- the corner sum $1-\varepsilon$ is smaller, because $2(1+\varepsilon)>2+\varepsilon$.

The bound $0.6$ at $\varepsilon=1/2$ agrees with the certified enhancement bound $0.602011$ of
the 2026-12-02 file. ∎

**§3 (sketch).** Use $\lambda n$ uses for phase 1 (rate-$C$ codeword for user 1), $\lambda n$ for
phase 2, and $\mu n$ for phase 3.
- Phase 3 carries a Slepian–Wolf bin index of $S^{\lambda n}$ as a common message at rate $C$.
- Receiver $i$ recovers $S^{\lambda n}$ from the bin and its side information $K_i^{\lambda n}$
  if $\mu C>\lambda H_i$ (decoding with side information, as in Tuncel's broadcast-with-side-
  information).
- Then it decodes its phase codeword from $(K_i,S)$ at rate $C+I_i$ per phase letter. The phase
  inputs are uniform and independent of the other phase, so
  $I(X;Y_1,S\,|\,Y_1')=I(X;Y_1)+I(X;S|K_1)$.
- Time sharing between $S$ and its receiver-swapped copy symmetrises $I_i$ and $H_i$. With
  $\mu C=\lambda\bar H$, the sum rate is $2\lambda(C+\bar I)/(2\lambda+\mu)$, which equals the
  display in Claim 3.

The comparison with $C$ reduces to $2\bar I>\bar H$, i.e. $F>0$. A compress-and-forward variant
(receiver decodes its message without decoding $S$) has constraint $R\le C+\mu C-H(S|X,K_i)$
and leads to the same threshold. The full error analysis is not written out, hence the
`[sketch]` label. Claim 5's *negative* outcomes are statements about $F$ only; they do not use
the sketch.

**§4.** For (a), receiver 1 knows $S$ iff it received both $X$ and $X'$. So
$H(S|K_1)=1-(1-\varepsilon)^2$. Given $X$, $S$ is unknown iff $X'$ was erased, so
$H(S|K_1,X)=\varepsilon$. Hence $F_1=2\varepsilon-\varepsilon^2-2\varepsilon=-\varepsilon^2$,
and $F_2$ is the same by symmetry.

For (b), take a block of $N$ aligned pairs. The useful event
$\{E_1,\bar E_2,\bar E_1',E_2'\}$ has probability $x^2$, $x=\varepsilon(1-\varepsilon)$.
- Receiver 1 knows $(E_1,E_1')$; given a candidate ($E_1\bar E_1'$, probability $x$), the
  useful bit has conditional probability $x$. So announcing the pattern costs at least
  $N x\,h_2(x)$ common bits to receiver 1, and the same to receiver 2. The XOR values cost
  $Nx^2$ further common bits.
- Each XOR bit delivers one bit to each user. The remaining erasures are retransmitted plainly
  at rate $C$.
- Bit-counting: $2N$ bits are delivered in $2N+N\,[xh_2(x)+x^2+2(\varepsilon-x^2)]/(1-\varepsilon)$
  channel uses, so the sum rate is $2(1-\varepsilon)/(2+xh_2(x)-x^2)$.
- This exceeds $1-\varepsilon$ iff $x^2>xh_2(x)$, i.e. $x>h_2(x)$. That is false on
  $(0,1/2]$, because $h_2(x)\ge 2x>x$ there.

**§5.** The code is `code/one-round-retransmission/one_round.py`. It enumerates the 64 joint
atoms of $(X,X',N_1,N_2,N_1',N_2')$ and computes $F$ exactly in floating point for a
deterministic table $S:\{0,1\}^6\to[K]$. It then hill-climbs over single-entry changes.
Stochastic $S$ was probed separately with an L-BFGS run on softmax tables, using an analytic
gradient checked against finite differences. It never found $F>0$ on the plain channels, and
its local optima were mostly negative.

What this does *not* establish:
- that $\max F=0$ (hill climbing is local, and the search over $K\ge5$ and stochastic $S$ is
  thin);
- anything outside the one-round family (Claim 6).

## Verification

- `results.txt` in the code directory holds the 27 runs (channels × $K\in\{2,3,4\}$), seed 0.
  They were reproduced by `bash -c 'for a in "bsc 0.05" ... ; do for k in 2 3 4; do python3 one_round.py $a $k 40; done; done'`
  with system `python3` + numpy.
- Sanity checks:
  - $S=X$ and $S=(X,X')$ give $F=0$ by hand ($F_1=h,F_2=-h$, resp. $0,0$).
  - The informed-BEBC optimum's implied rate (0.59756) lies below the known informed capacity
    0.6, as it must.
- Claim 2's upper bound coincides with the earlier certified enhancement value at
  $\varepsilon=1/2$.
- No Lean formalization. The only proved statements are elementary (§2, §4) or quotations (§1).
- Not independently reviewed.

## Dead ends

- **Transferring the BEC XOR mechanism to the BSC.** Every natural update has
  $F=h_2(p\star p)-2h_2(p)<0$ per receiver:
  - $S=X\oplus X'$;
  - $S=Y_2\oplus Y_1'$ (overheard outputs);
  - $S=Z_1\oplus Z_2'$ (noises).

  More generally, quantised overheard outputs $V=Y_2\oplus\mathrm{Bern}(q)$ need
  $h_2(p\star p\star q)+h_2(q)>2h_2(p\star q)$. That fails because
  $u\mapsto h_2((1-e^{-u})/2)$ is concave. (This complements the symbol-wise XOR dead end
  recorded in the 2026-12-02 file.)
- **Using the BEBC as a "solved" benchmark for symmetric gains.** The benchmark is the
  erasure-informed channel. In the plain channel the same mechanism is consumed by the cost of
  telling each receiver which of its erasures the other receiver overheard (Claim 4(b)). The
  symmetric BEBC and the symmetric BSC are therefore *both* open for a sum-rate gain, as far as I
  can tell.
- **Proving Claim 6 by a per-receiver inequality** $I(S;X|K_1)\le H(S|X',K_2)$ fails:
  $S=Y_2$ violates it on the BSC, while $F<0$ still holds there. Any proof must use both
  receivers jointly. I did not find one in the time budget.

## Novelty check

Read on 2026-12-08:
- Wu–Wigger arXiv:1401.6219 (full PDF text, Introduction, §IV, §X);
- Venkataramanan–Pradhan arXiv:1105.2311 (full PDF text, §I and the examples section);
- Shayevitz–Wigger arXiv:1012.6012 (PDF text; I found no erasure discussion through text search,
  since the extraction loses some content).

The erasure-informed caveat itself is in Wu–Wigger. My contribution is recording that the
catalog and two earlier attempts apply it to the plain channel, and that the symmetric plain
BEBC is therefore an open companion to the symmetric BSC question. I did not read the
Georgiadis–Tassiulas or Wang papers themselves, so Claim 2's upper bound inherits their model as
described by Wu–Wigger.

The one-round figure of merit $F$ and the numerical separation (Claim 5) are, to my knowledge,
not in these sources. They are elementary, and I claim no theorem from them.

## References

- Prior attempts:
  - `2026-12-02-claude-opus-5-5-left-ce-and-bsc-window.md` (Claims 7–9; correction added);
  - `2026-12-02-codex-open-network.md`;
  - `2026-12-03-codex-wave-dmbc-feedback.md`;
  - `2026-12-03-codex-attack-dmbc-feedback.md` (Dead ends; correction added);
  - `2026-12-06-claude-opus-5-5-bsc-feedback-literature.md`.
- Y. Wu and M. Wigger, "Coding schemes with rate-limited feedback that improve over the
  nofeedback capacity for a large class of broadcast channels," IEEE Trans. Inf. Theory, 2016;
  arXiv:1401.6219.
- R. Venkataramanan and S. S. Pradhan, "An achievable rate region for the broadcast channel with
  feedback," IEEE Trans. Inf. Theory 59(10):6175–6191, 2013; arXiv:1105.2311.
- O. Shayevitz and M. Wigger, "On the capacity of the discrete memoryless broadcast channel with
  feedback," IEEE Trans. Inf. Theory 59(3):1329–1345, 2013; arXiv:1012.6012.
- L. Georgiadis and L. Tassiulas, "Broadcast erasure channel with feedback — capacity and
  algorithms," NetCod 2009, pp. 54–61. (Not read; model as described by Wu–Wigger.)
- C.-C. Wang, "On the capacity of 1-to-K broadcast packet erasure channels with channel output
  feedback," IEEE Trans. Inf. Theory 58(2):931–956, 2012. (Not read; same caveat.)
- E. Tuncel, "Slepian–Wolf coding over broadcast channels," IEEE Trans. Inf. Theory
  52(4):1469–1482, 2006.
- G. Kramer, "Capacity results for the discrete memoryless network," IEEE Trans. Inf. Theory
  49(1):4–21, 2003.
