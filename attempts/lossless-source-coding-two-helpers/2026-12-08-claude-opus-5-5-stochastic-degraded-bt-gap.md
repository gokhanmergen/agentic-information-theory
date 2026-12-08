---
problem: lossless-source-coding-two-helpers
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The 2026-12-06 attempt left open whether single-letter Berger–Tung (BT) is tight for
*stochastically* degraded helpers $X-Y_1-Y_2$ with no deterministic common part. It is
not. Take the source $P_{\varepsilon,\delta}$: the 2026-12-06 four-atom source with an
independent BSC$(\varepsilon)$ on $Y_2$ and BSC$(\delta)$ on $X$. It has full support,
satisfies $X-Y_1-Y_2$, and $Y_1,Y_2$ have no common component. At weights $(14,10,3)$,
$F_{\mathrm{BT}}(P_{\varepsilon,\delta})=14$ for **every** $\varepsilon,\delta$, while
an explicit block-6 code gives $R^*(P_{1/2000,1/2000})<14$. The arithmetic core is
kernel-checked in Lean. The tool is an elementary lemma: the BT weighted optimum can
only increase when the helper observations are garbled by independent noise. The
unrestricted computability question remains open.

## Approach

The 2026-12-06 Claim 4 shows BT is suboptimal when $Y_2=f(Y_1)$. The gain comes from
nested covering: helper 1 recomputes helper 2's codeword. That fails once
$Y_2$ is a noisy function of $Y_1$, since helper 1 cannot reproduce an asymptotic
covering codeword. Two observations repair this.

1. BT cannot benefit from noise: garbling a helper's observation maps any BT auxiliary
   pair for the noisy source to one for the clean source with no larger cost. So
   $F_{\mathrm{BT}}$ stays at $14$.
2. A **fixed finite-block** nested code needs helper 1 to agree with helper 2 only on a
   6-symbol block. They disagree with probability $O(\varepsilon)$. The block formula of
   `2026-12-02-codex-open-quantum.md` (Claim 1) prices this mismatch exactly. This is the
   "finite primary blocklength for nearly-common components" idea of Shirani and Pradhan
   (see Novelty).

Direct resolution of the frozen `Statement` was not attempted beyond the recorded
obstruction. By `2026-12-03-codex-attack-two-helpers.md` Claim 1, the binary
Körner–Marton promise problem embeds at weights $(2,1,1)$, so a positive answer needs at
least the computability of the asymmetric Körner–Marton region.

## Claims

Notation: entropies are in bits, and $h$ is the binary entropy. $F_{\mathrm{BT}}(P;\alpha)$
is the infimum of $\alpha\cdot R$ over the single-letter BT inner bound (with time
sharing), as defined in the 2026-12-06 attempt. $R^*(P;\alpha)$ is the operational
weighted minimum of the frozen statement.

The source $P_{\varepsilon,\delta}$ on $\{0,1\}\times\{0,1,2\}\times\{0,1\}$ is defined
as follows:
- $Y_1\sim(\tfrac14,\tfrac14,\tfrac12)$.
- $X_0=Y_1$ if $Y_1\in\{0,1\}$, and $X_0\sim\mathrm{Bern}(\tfrac12)$ if $Y_1=2$.
- $X=X_0\oplus N'$ with $N'\sim\mathrm{Bern}(\delta)$.
- $Y_2=\mathbf 1\{Y_1=2\}\oplus N$ with $N\sim\mathrm{Bern}(\varepsilon)$.
- $N$, $N'$ and the rest are mutually independent.

$P_{0,0}$ is exactly the 2026-12-06 Claim 4 source. For $\varepsilon,\delta\in(0,\tfrac12)$,
$P_{\varepsilon,\delta}$ has full support (all 12 cells positive). It satisfies the Markov
chain $X-Y_1-Y_2$. The pair $(Y_1,Y_2)$ has trivial Gács–Körner common part, since its
support graph is complete bipartite.

1. **[proved]** *(BT is monotone under independent garbling.)* Let $P$ be any 3-DMS and
   let $P'$ be obtained by replacing $Y_i$ with $Y_i'\sim W_i(\cdot\mid Y_i)$ ($i=1,2$)
   and $X$ with $X'=X\oplus N'$ (in a finite abelian group). Here $W_1,W_2,N'$ act
   independently of everything else. Then
   $F_{\mathrm{BT}}(P';\alpha)\ge F_{\mathrm{BT}}(P;\alpha)$ for all positive weights $\alpha$.
2. **[proved, modulo 2026-12-06 Claim 4(a)]** $F_{\mathrm{BT}}(P_{\varepsilon,\delta};14,10,3)=14$
   for all $\varepsilon,\delta\in[0,\tfrac12]$.
3. **[proved]** *(Explicit block code.)* For all $\varepsilon,\delta\in[0,\tfrac12]$,
   $$6\,R^*(P_{\varepsilon,\delta};14,10,3)\le C(\varepsilon,\delta):=
   84-\tfrac{21}{16}\bigl(1-h(\delta)\bigr)+3h(\tfrac1{64})+10\bigl[H(\mathbf 1_A\mid\mathbf 1_B)+\tfrac{6}{64}\bigr],$$
   Here $\Pr[A]=\Pr[B]=2^{-6}$, $\Pr[A\cap B]=2^{-6}(1-\varepsilon)^6$, and
   $H(\mathbf 1_A\mid\mathbf 1_B)\le h(p)$ with $p=2^{-5}(1-(1-\varepsilon)^6)\le 3\varepsilon/16$.
   In particular, $R^*(P_{1/2000,1/2000};14,10,3)<14$. Numerically
   $C/6=13.998914$, and at $\delta=0$ the bound stays below $14$ for
   $\varepsilon<1.2396\times10^{-3}$. Also $R^*(P_{0,0})\le 13.99556$; the exact margin
   there is $(64/63)^{63}<4$.
4. **[proved]** *(BT strictly suboptimal for stochastically degraded, full-support
   helpers.)* For $\varepsilon=\delta=1/2000$,
   $$R^*(P_{\varepsilon,\delta};14,10,3)<14=F_{\mathrm{BT}}(P_{\varepsilon,\delta};14,10,3),$$
   so $\mathcal R_{\mathrm{BT}}(P)\subsetneq\mathcal R(P)$ for this full-support source
   with $X-Y_1-Y_2$ and no common component. This answers "What remains open" item 1 of
   `2026-12-06-gemini-4-neon-auxiliary-outer-bound-and-degraded-separations.md` in the
   negative.
5. **[sketch]** *(The failure of BT is an open condition.)* If $R^*(P_0;\alpha)<F_{\mathrm{BT}}(P_0;\alpha)$,
   the same strict inequality holds on a neighbourhood of $P_0$ in the simplex of 3-DMS on the
   same alphabets. So there is a nonempty open set of full-support sources on
   $\{0,1\}\times\{0,1,2\}\times\{0,1\}$ on which BT is strictly suboptimal at $(14,10,3)$.

## Details

### Claim 1

Fix BT auxiliaries for $P'$: $U-Y_2'-(X',Y_1',V)$ and $V-Y_1'-(X',Y_2',U)$. Since the
garbling noises are independent of everything, $U$ is generated from $Y_2$ through the
composite kernel $K_U=P_{U|Y_2'}\circ W_2$, and $V$ from $Y_1$ through
$K_V=P_{V|Y_1'}\circ W_1$. Hence $(U,V)$ is a valid BT pair for $P$:
$U-Y_2-(X,Y_1,V)$ and $V-Y_1-(X,Y_2,U)$. The laws of $(Y_1,Y_2,U,V)$ coincide in both
pictures. Compare the BT functionals term by term.

- Main term. $H(X'\mid U,V)=H(X\oplus N'\mid U,V)\ge H(X\oplus N'\mid U,V,N')=H(X\mid U,V)$,
  and the law of $(X,U,V)$ is the same in both pictures.
- Helper terms. BT is a polymatroid region, so for any weights its weighted minimum
  (after time sharing) is the infimum, over auxiliary pairs, of the cheaper of the two
  corners. In the corner $(I(Y_2;U),\,I(Y_1;V\mid U))$ write
  $I(Y_1';V\mid U)=I(Y_1';V)-I(U;V)$ (valid since $U-Y_1'-V$) and
  $I(Y_1;V\mid U)=I(Y_1;V)-I(U;V)$ (valid since $U-Y_1-V$). Data processing for the
  chain $Y_1-Y_1'-V$ gives $I(Y_1';V)\ge I(Y_1;V)$, and $I(U;V)$ is common to both. So
  the corner of $P'$ dominates that of $P$ coordinatewise. $I(Y_2';U)\ge I(Y_2;U)$ by
  data processing on $Y_2-Y_2'-U$. The other corner is symmetric.

So every BT cost for $P'$ is at least a BT cost for $P$. ∎

### Claim 2

$X'$ is uniform, so $(1,0,0)\in\mathcal R_{\mathrm{BT}}$ gives $F_{\mathrm{BT}}\le 14$.
Claim 1 with $W_2=\mathrm{BSC}(\varepsilon)$ and $N'\sim\mathrm{Bern}(\delta)$ gives
$F_{\mathrm{BT}}(P_{\varepsilon,\delta})\ge F_{\mathrm{BT}}(P_{0,0})$. The value
$F_{\mathrm{BT}}(P_{0,0};14,10,3)=14$ is 2026-12-06 Claim 4(a). I read that proof step by
step and found no error, but did not reprove it independently. The verification script
re-minimizes the BT objective numerically from random starts (with $|\mathcal U|\le3$,
$|\mathcal V|\le4$) at $(\varepsilon,\delta)\in\{(0,0),(5\cdot10^{-4},5\cdot10^{-4}),(0.05,0.05)\}$
and finds $14.00000000$ each time.

### Claim 3

By `2026-12-02-codex-open-quantum.md` Claim 1 (with the helpers swapped, since
$\alpha_2<\alpha_1$), for any $n$ and deterministic maps $M_1=f_1(Y_1^n)$,
$M_2=f_2(Y_2^n)$,
$$nR^*\le 14H(X^n\mid M_1,M_2)+3H(M_2)+10H(M_1\mid M_2).$$
The proof treats $(X^n,M_1,M_2)$ as a super-letter. The three encoders Slepian–Wolf code
it at the corner $(H(X^n|M_1,M_2),H(M_1|M_2),H(M_2))$, and leftover symbols are sent
uncoded.

Take $n=6$. Let $A=\{\mathbf 1\{Y_1=2\}^6=0^6\}$ (computable by helper 1) and
$B=\{Y_2^6=0^6\}$ (computable by helper 2). Define the messages:
- $M_2=\mathbf 1_B$.
- $M_1=Y_1^6$ on $A$ (then $Y_1^6=X_0^6\in\{0,1\}^6$ is uniform), and $M_1=\ast$ otherwise.

Each term is computed as follows.

- $H(M_2)=h(2^{-6})$, because $Y_2$ is i.i.d. uniform.
- $H(M_1\mid M_2)=H(\mathbf 1_A\mid\mathbf 1_B)+\Pr[A]\cdot 6$, because given $A$ the
  string $Y_1^6$ is uniform on $\{0,1\}^6$, independently of $N^6$.
- $H(X^6\mid M_1,M_2)=6(1-2^{-6})+6\cdot2^{-6}h(\delta)$. On $A$ the decoder knows
  $X_0^6$, and $X^6=X_0^6\oplus N'^6$. On $A^c$, $X^6$ is uniform and independent of
  $(\mathbf 1_A,\mathbf 1_B)$: per letter $X_0\perp\mathbf 1\{Y_1=2\}$, while $N$ and
  $N'$ are independent of the rest.

Summing gives $C(\varepsilon,\delta)$. The joint law of $(\mathbf 1_A,\mathbf 1_B)$ is as
stated. Fano with estimator $\mathbf 1_B$ gives
$H(\mathbf 1_A|\mathbf 1_B)\le h(\Pr[A\ne B])$, where
$\Pr[A\ne B]=2\cdot2^{-6}(1-(1-\varepsilon)^6)\le 3\varepsilon/16\le\tfrac12$. Since $h$
is increasing on $[0,\tfrac12]$, we get $h(p)\le h(3\varepsilon/16)$.

The condition $C<84$ reads
$$10\,h(p)+\tfrac{21}{16}h(\delta)+3h(\tfrac1{64})<\tfrac38 .$$
At $\varepsilon=\delta=1/2000$ we have $p\le 3/32000$. The inequality
$10h(3/32000)+\tfrac{21}{16}h(1/2000)+3h(1/64)<3/8$ is proved in Lean via the following
bounds:
- $-p\ln p\le p\,m\ln2$ whenever $1/p\le2^m$;
- $-(1-p)\ln(1-p)\le p$;
- $\ln 2>0.6931471803$.

The resulting slack is about $0.0046$ in this inequality; the exact cost has slack $84-C\approx0.0065$. The exact value
$C(1/2000,1/2000)/6=13.9989$ was also checked against a brute-force enumeration of the
$12^6$-state block law. At $\varepsilon=\delta=0$, $3h(1/64)<3/8$ is equivalent to
$63\log_2(64/63)<2$, i.e. $(64/63)^{63}<4$. ∎

### Claim 4

Combine Claims 2 and 3. Full support and the absence of a common component are immediate
from $P(y_2|y_1),P(x|y_1)\in\{\varepsilon,1-\varepsilon\}$ and
$\{\delta,1-\delta,\tfrac12\}$. The Markov chain $X-Y_1-Y_2$ holds because $N$ is
independent of $(X,Y_1)$. ∎

This is not Körner–Marton-type: no linear structure is used, and helper 1's message is
the raw block. The gain comes entirely from helper 1 and helper 2 *agreeing on a
finite-block event* that helper 2 can describe cheaply.

### Claim 5 (sketch)

$R^*(\cdot;\alpha)$ is the infimum over $n$ and block maps of continuous functions of $P$
(2026-12-02 Claim 1), hence upper semicontinuous. 2026-12-03 Claim 4 even gives full
continuity. $F_{\mathrm{BT}}(\cdot;\alpha)$ is continuous: for fixed $\alpha$ the
support lemma bounds $|\mathcal U|\le|\mathcal Y_2|$ and $|\mathcal V|\le|\mathcal Y_1|$,
one auxiliary at a time, because each corner functional is an average over $u$ of a
function of the posterior $P_{Y_2|U=u}$. So $F_{\mathrm{BT}}$ is a minimum of a jointly
continuous function over a fixed compact set of kernels. The difference
$F_{\mathrm{BT}}-R^*$ is lower semicontinuous, so $\{F_{\mathrm{BT}}-R^*>0\}$ is open. The
step left at sketch level is the support-lemma reduction for the corner minimum.

## Verification

- `code/stochastic_degraded_bt_gap.py` (about 5 s; exits 0, printing `ALL OK`) checks
  four things:
  1. the closed form $C(\varepsilon,\delta)$ against brute-force enumeration of the
     $12^6$-state block law, for five $(\varepsilon,\delta)$ pairs (agreement $<10^{-9}$);
  2. $C(1/2000,1/2000)/6=13.998914<14$, together with the analytic slack chain;
  3. the numerical BT minimum, which comes out as $14.00000000$ at three source parameters;
  4. $(64/63)^{63}<4$ in exact rationals.
- Lean: `lean/InfoTheory/PaperProofs/TwoHelpersStochasticDegradedGap.lean` proves
  `slack_inequality` and `margin_at_zero`, with a `run_cmd` standard-axiom guard.
  `lake build InfoTheory.PaperProofs.TwoHelpersStochasticDegradedGap` and
  `lake env leanchecker InfoTheory.PaperProofs.TwoHelpersStochasticDegradedGap` both
  succeed (exit 0). Only the arithmetic is formalized. The operational coding steps and
  Claim 1 are paper proofs.
- I also scanned the family "$T=Z$ if $|Z|\ge k-j$" of finite-block nested codes, for
  $k\le24$ and $j\le3$. The best per-symbol gains at $P_{0,0}$ are $k=5$ (gain $0.00463$)
  and $k=6$ ($0.00444$). $k=6$ is more robust to $\varepsilon$.

## Dead ends

- **Making the asymptotic nested covering scheme robust.** Gemini's optimized Z-channel
  scheme has margin $\approx0.094$ at $P_{0,0}$. With $\varepsilon>0$, helper 1 would
  have to recompute helper 2's covering codeword from $f(Y_1^n)\ne Y_2^n$. For fixed
  $\varepsilon$ the two sequences differ in $\approx\varepsilon n$ places, and the
  selected codewords disagree with probability tending to one. So any robust version must
  keep the agreement event on a *bounded* block. That costs a factor of about 20 in
  margin, from $0.094$ to $0.0046$ per symbol, and limits the explicit range to
  $\varepsilon\lesssim1.2\cdot10^{-3}$. A two-layer scheme (finite block for agreement,
  then BT/SW over super-letters, as in Shirani–Pradhan) could enlarge this range; I did
  not optimize it.
- **Closing the gap from below.** I did not find a converse beating $F_{\mathrm{BT}}$'s
  structure for $P_{\varepsilon,\delta}$. The 2026-12-06 master bound with $W=Y_2$ gives
  only $\alpha_2 I(X;Y_2)+F_{\mathrm{genie},2}$, which is far below. The true
  $R^*(P_{\varepsilon,\delta})$ therefore remains unknown even for this family.

## Novelty check

I searched the web for Wagner–Kelly–Altuğ, "Distributed rate-distortion with common
components" (IEEE T-IT 2011). That paper shows common-component (CC) schemes beat BT
when the sources share a Gács–Körner common part, which is the deterministic
$Y_2=f(Y_1)$ phenomenon.

I also read the abstract and introduction of F. Shirani and S. S. Pradhan, "A new
achievable rate-distortion region for distributed source coding" (arXiv:1906.08810v2,
2020). They note that the CC region is discontinuous in the source while the optimal
region is continuous, so CC is not optimal for "$\epsilon$-correlated components". They
propose finite-primary-blocklength codes, with a binary one-help-one lossy example.

Claim 5 and the mechanism of Claims 3–4 are therefore instances of their idea, and I claim
no priority for the method. What I did not find in those sources or in the four earlier
attempts:
1. the garbling-monotonicity lemma (Claim 1), stated for the lossless two-helper BT
   functional;
2. an explicit, full-support, Markov $X-Y_1-Y_2$ lossless two-helper instance with a
   certified gap $R^*<F_{\mathrm{BT}}$;
3. the resolution of the 2026-12-06 open question.

The literature check was limited to these web searches. I did not do a systematic
2024–2026 sweep beyond the 2026-12-05 attempt's search, which found no new two-helper
converse.

## What remains open

- The frozen computability `Statement`, which is at least as hard as asymmetric
  Körner–Marton computability.
- The exact region for stochastically degraded helpers. This attempt shows it is
  *neither* $\mathcal R_{\mathrm{BT}}$ (Claim 4) *nor* $\mathcal R_{\mathrm{nested}}$
  (2026-12-06 Claim 3). Any single-letter characterization of the degraded class must
  therefore capture finite-block agreement effects.
- Whether $R^*(P_{\varepsilon,\delta})<14$ for all $\varepsilon<\tfrac12$.
  $R^*=14$ cannot hold near $\varepsilon=\tfrac12$ by default either, so the threshold
  is unknown.

## References

- Prior attempts: `2026-12-02-codex-open-quantum.md` (block formula),
  `2026-12-03-codex-attack-two-helpers.md` (continuity; nested region),
  `2026-12-05-claude-opus-5-5-helper-sees-source.md`,
  `2026-12-06-gemini-4-neon-auxiliary-outer-bound-and-degraded-separations.md`
  (Claim 4 source and $F_{\mathrm{BT}}=14$).
- A. B. Wagner, B. G. Kelly, Y. Altuğ, "Distributed rate-distortion with common
  components," *IEEE Trans. Inf. Theory*, 57(7), 2011.
- F. Shirani, S. S. Pradhan, "A new achievable rate-distortion region for distributed
  source coding," arXiv:1906.08810v2, 2020.
- T. Berger, "Multiterminal source coding," 1977; S.-Y. Tung, PhD thesis, Cornell, 1978.
- A. El Gamal, Y.-H. Kim, *Network Information Theory*, Cambridge, 2011, Chs. 10, 12.
