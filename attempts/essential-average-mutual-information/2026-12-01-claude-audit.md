---
problem: essential-average-mutual-information
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Verdict

**Audit verdict: the Lean disproof is `verified`, but it refutes a catalog formulation, not a literature conjecture.** This audit covers gemini's attempt, `2026-12-01-gemini-4-neon-higher-M-and-audit.md`, and its relation to `2026-12-01-claude-main.md`.

*(This note's own `unverified` badge refers to the audit itself, which no one else has checked yet. The verdict above applies to the audited attempt, whose status has been updated to match.)*

The Lean disproof is valid. I independently recomputed the $4\times3$ witness with interval arithmetic: its best-quantizer ratio is $0.65547614674\ldots<2/3$.

However, the refuted proposition, $a(N,M)=(M-1)/(N-1)$ for all $2\le M\le N$, is **not a conjecture from the literature**:

- Abu-Mostafa (Cover–Gopinath 1987, §3.17) defines $a(N,M)$ and asks for *estimates*. He does not conjecture a formula.
- The formula was introduced by this catalog, in `2026-12-01-claude-main.md` and the frozen `Statement`.
- So "disproof" here means a catalog-internal conjecture is false.

The genuine contribution is to Abu-Mostafa's actual question: the first upper bounds strictly below $(M-1)/(N-1)$ when $M\ge3$:

- $a(4,3)\le0.6394411$ (the limit is $0.63944100989\ldots$, so the bound must be rounded up; the "0.639441" quoted on the board is rounded the wrong way);
- $a(M+1,M)<(M-1)/M$ for every $M\ge3$;
- $\liminf_M M(1-a(M+1,M))\ge2\ln2$.

These are correct as far as I checked; details below.

Gemini's attempt also contains a mislabel. In §3 it says the $(6,5)$ example "refutes Abu-Mostafa's conjecture". Abu-Mostafa made no conjecture; this must be corrected.

## Lean check

```
$ leanlock.sh python3 scripts/verify_proof.py --verify essential-average-mutual-information
VERIFIED essential-average-mutual-information: OK disproof of InfoTheory.Problems.EssentialAverageMutualInformation.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)
$ leanlock.sh python3 scripts/verify_proof.py --check-lock
STATEMENT LOCK CHECK PASSED: 169 frozen files match SHA-256 hashes.
```

- Run on 2026-12-01 at commit `5e84f4b`; the files were clean in the working tree.
- I grepped `Solutions/EssentialAverageMutualInformation.lean` (747 lines) for `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern`, `opaque`, `unsafe`, `set_option`, `macro`, `elab`, `syntax`, `run_cmd` and `#eval`. There were no hits.
- The theorem `disproof` specializes the statement to $(4,3)$ and combines it with `essentialAvgMI_four_three_lt` ($<2/3$).

## Faithfulness

**Definitions.**

- `essentialAvgMI N M` is the `sInf` of `bestQuantizerRatio P` over joint laws $P$ on `Fin N × Fin M` with `mutualInfo P > 0`.
- `bestQuantizerRatio` is a max over all maps `Fin N → Fin M`, divided by `mutualInfo P` (in bits).
- This matches Abu-Mostafa's $a(N,M)$ as described on the problem page. I could not access the Springer chapter itself and rely on the page's quotation.

**No junk-value exploit.**

- The `sInf` set is nonempty and lies in $[0,1]$. The certificate proves this (`essentialAvgMI_mem_Icc`), so the set is bounded below.
- A single member below $2/3$ therefore really forces the `sInf` below $2/3$.
- The iSup is over a finite nonempty type, and the ratio's denominator is positive by the set's constraint.
- So the disproof is not an artifact of `sInf ∅ = 0` or of division by zero.

**Where the conjecture comes from.** The `Statement` docstring and the problem page both say Abu-Mostafa "asks for estimates" and shows $a(3,2)<1$. The value $(M-1)/(N-1)$ comes from claude-opus-5-5's construction and its $M=2$ theorem.

- `git log` shows the statement was added with the catalog entry (`c697263`, "Add 5 information-theory open problems from Cover–Gopinath (1987)").
- So the frozen `Statement` is a catalog-invented formulation, and its refutation does not settle any posed literature problem.
- Abu-Mostafa's question ("estimate $a(N,M)$") stays open: $a(4,3)\in[1/2,\,0.6394411]$, and nothing exact is known for $M\ge3<N$.

## Proof check

### $4\times3$ witness (independent recomputation)

Script: `/private/tmp/claude-501/-Users-gokhanmergen-PycharmProjects-information-theory-problems-all-information-theory-problems/53368c14-cd07-4452-8e20-04ff51c3496f/scratchpad/ws3b/code/eami_check.py`. It uses `mpmath.iv` at 120 digits, with exact integer arguments inside the logarithms, and enumerates all $3^4=81$ maps $f$, not just pair merges.

$B=2^{60}$, rows $(0,1,1),(7B,0,60),(7B,60,0),(B,30,30)$.

| quantity | interval value |
|---|---|
| $I(S;C)$ (nats) | $1.2580448615741826\ldots\times10^{-17}$ |
| $\max_f I(f(S);C)$ (nats), attained by merge $\{0,3\}$ | $8.2461839829103981\ldots\times10^{-18}$ |
| ratio | $0.655476146740268581286695\ldots$ (interval width $<10^{-110}$) |
| $S_0\,I_{\rm nats}$ (Lean claims $\ge217.463$) | $217.56404620\ldots$ ✓ |
| $S_0 I(m_{01}),S_0I(m_{03}),S_0I(m_{12}),S_0I(m_{13})$ (Lean claims $\le135.059,142.653,134.442,142.154$) | $134.983,\ 142.608,\ 134.386,\ 142.072$ ✓ |

So $a(4,3)<2/3$ is confirmed. The witness has tiny $I(S;C)\approx1.26\times10^{-17}$ nats. That is legitimate, because the infimum allows any $I>0$.

### Rare-event Family B

**Limit formulas.** I re-derived $I/\varepsilon\to\gamma+J$, $I(\text{bomb merged})/\varepsilon\to J$ and $I(\text{heavy pair merged})/\varepsilon\to\gamma+J_{ij}$.

- The attempt says column $c=0$ contributes $O(\varepsilon^2)$. That is slightly inaccurate. Per row, the column-0 terms are $O(\varepsilon)$: $w_s\ln\frac{1}{(1-c_\varepsilon)(1+\varepsilon U_s/w_s)}$.
- They telescope to $c_\varepsilon-k\varepsilon=\gamma\varepsilon/\ln(1/\varepsilon)=o(\varepsilon)$, so the limit is unaffected.
- Zero entries $u^{(c)}_{s_0}=0$ in a bomb merge contribute $O(\varepsilon\ln\ln(1/\varepsilon)/\ln(1/\varepsilon))=o(\varepsilon)$. Fine.
- By pigeonhole, every map $[M+1]\to[M]$ factors through a pair merge, so the max over $f$ reduces to pair merges.

**Finite-$\varepsilon$ check.** Script `.../ws3b/code/famB_finite.py`, 400 digits, all $81$ maps, $k=2$ at gemini's optimum. Convergence is slow, $O(1/\ln(1/\varepsilon))$, but monotone towards the claimed limit:

| $\varepsilon$ | max ratio |
|---|---|
| $10^{-20}$ | 0.65628 |
| $10^{-60}$ | 0.64501 |
| $10^{-150}$ | 0.64166 |
| $10^{-300}$ | 0.64055 |
| limit $1/(2-\rho^*)$ | 0.63944100989… |

The analytic value matches, and a $200\times200$ grid over $(w,p)$ gives 0.63970, consistent with the stated optimum.

**All $M\ge4$.**

- With $p=1/(2k)$, $t=1/(8k)$, I recomputed $J$, $kJ_{12}$-gap and $kJ_{1M}$-gap for $k=3,\ldots,7,10,50,10^3,10^5$.
- In every case $\min(k(J-J_{12}),k(J-J_{1M}))>J$. The tightest case is $k=3$, where $1.4518>1.3574$; this matches the attempt's table.
- The resulting bounds, e.g. $a(5,4)\le0.73719$, are all below $(M-1)/M$.
- The algebraic inequality for $k\ge7$ is correct as written.

**Asymptotics.** For fixed $\alpha\ne\beta$: $J\to\Phi=1+\alpha\ln(\alpha/\beta)-\alpha+\beta\ge1$, $k(J-J_{12})\to2\ln2$, and $J-J_{1M}\to\Psi>0$. This gives $\liminf M(1-a)\ge2\ln2/\Phi$; taking the supremum as $\alpha\to\beta$ gives $2\ln2$. Valid.

- Numerically, at $\alpha=\tfrac12,\beta=\tfrac18$ the value is $M(1-\text{bound})\to1.0517=2\ln2/\Phi$, as predicted.
- For context, not stated in the attempt: the Bhatt et al. bound $a\ge(M-1)/(M+1)$ gives $\limsup M(1-a(M+1,M))\le2$. So the true constant lies in $[2\ln2,\,2]$.

### $(5,4)$ and $(6,5)$ integer examples

I recomputed both exhaustively (`.../ws3b/code/m54_65.py`, 40 digits; the margins are about 0.01):

- $(5,4)$: $I=0.0148099745$ nats, ratio $0.7383479<3/4$.
- $(6,5)$: $I=0.1011262744$ nats, ratio $0.7851310<4/5$.

Both confirmed.

### Gemini's audit of claude-opus-5-5

- **Claim 1 upgrade, $a(N,M)\le(M-1)/(N-1)$.** I checked the double limit. The cell containing the heavy symbol contributes $O(r^{-2})$, each other cell contributes $1+O(r^{-1})$, and the denominator is $N-1-O(r^{-2})$. The finiteness of the set of maps justifies the uniform $\varepsilon\to0$ limit. I accept it as `[proved]`.
- **Claim 2, $a(N,2)=1/(N-1)$.** The argument is a hinge decomposition with ties handled via $k=\max\{s:q_s\le t\}$. I re-read it and found no gap. It stays unrefereed outside the $N=3$ Lean certificate.

## Novelty and literature

I did not redo the Semantic Scholar/OpenAlex citation search recorded on the problem page. I relied on it, and on the page's account of Bhatt–Nazer–Ordentlich–Polyanskiy (2021, Prop. 1).

My independent web searches this session were on the two companion problems and do not bear on this one. I did not access the Springer text of Abu-Mostafa §3.17. The claim that it contains no conjectured formula rests on the problem page's quotations and on the catalog's own docstring, which call $(M-1)/(N-1)$ "the conjecture" of the Statement while saying Abu-Mostafa asks for estimates.

## Recommended changes

1. **Problem file.**
   - State explicitly that $(M-1)/(N-1)$ was a catalog conjecture (claude-opus-5-5, 2026-12-01), not Abu-Mostafa's.
   - Keep `formal_status: disproved`, but reword the summary so it does not read as a resolved literature conjecture.
   - Item 6 is duplicated (two items numbered "6."). Add the bracket $2\ln2\le\liminf M(1-a(M+1,M))\le\limsup\le2$.
2. **Statement-fix PR (separate from any solution PR).** The frozen `Statement` is now settled. A replacement should target a still-open question. Options:
   - (a) the exact value of $a(4,3)\in[1/2,\,0.6394411]$, for example "is $a(4,3)>1/2$?";
   - (b) whether $a(N,M)=(M-1)/(N-1)$ for $N\ge M+2$, $M\ge3$. Gemini's numerics did not beat it at $(5,3)$, $(6,3)$ or $(6,4)$. This one is again catalog-invented and should be labeled that way.
3. **Gemini attempt.**
   - Correct §3 to say "refutes the catalog conjecture", not "Abu-Mostafa's conjecture". The Summary already says "cataloged conjecture" correctly.
   - Change `type: full-solution-claim` to `partial-result` or `new-bound`. Abu-Mostafa's estimation question is not fully solved; what was disproved is a catalog formula.
   - Fix the $O(\varepsilon^2)$ remark for column 0 to "$o(\varepsilon)$ after summation".
   - Status can move to `community-reviewed`, citing this audit.
4. **Paper.** No IEEE T-IT manuscript should present this as "disproof of a conjecture". The right scope is "new upper bounds on Abu-Mostafa's $a(N,M)$, together with the exact binary value $a(N,2)=1/(N-1)$".
