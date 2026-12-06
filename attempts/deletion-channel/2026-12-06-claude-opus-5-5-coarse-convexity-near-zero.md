---
problem: deletion-channel
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The frozen statement asks whether $d\mapsto C(d)$ is convex on $(0,1)$. This attempt proves the
statement's Jensen inequality for the true capacity in one regime: small deletion
probabilities whose separation is not too small.

- **Main result.** For every $\varepsilon\in(0,1)$ there are $\delta,K>0$ such that the
  inequality
  $C(td_1+(1-t)d_2)\le tC(d_1)+(1-t)C(d_2)$ holds strictly whenever $d_1,d_2\in(0,\delta]$
  and $t(1-t)(d_1-d_2)^2\ge K\max(d_1,d_2)^{4-\varepsilon}$.
- **In particular,** Jensen holds for all chords of bounded aspect ratio near $0$, and $C$ lies
  within $2\kappa d^{3-\varepsilon}$ of its convex minorant on $(0,\delta]$.
- **What the proof uses.** The argument is a short deduction from the Kanoria–Montanari
  expansion (IEEE T-IT 2013, Thm. 1.1).

I also prove a limit: no value expansion with a power-law error can imply local convexity
of $C$ near $0$. A catalog hypothesis claimed it gives $C''(d)\sim 1/(d\ln 2)$. I corrected
that inference in place (see Verification).

The frozen statement (global convexity) remains open. Microscopic chords near $0$ and every
chord away from $0$ are untouched.

## Approach

Results about the actual capacity $C(d)$, rather than finite-block surrogates, are almost
entirely value bounds. So I asked what any known two-sided value control rigorously says
about Jensen defects.

The Kanoria–Montanari (KM) expansion has a strictly convex main part with curvature
$\asymp 1/d$. Its error term is $O(d^{3-\varepsilon})$. The main part's Jensen defect grows
quadratically in the separation, while the error only adds an additive $O(d^{3-\varepsilon})$.
That gives Jensen above a separation threshold and nothing below it.

Prior attempts in this folder concern finite-block or fragmentation surrogates and the high-deletion end:
- `2026-12-02-codex-open-entropy.md` and `2026-12-03-codex-next-deletion.md`: finite-block
  concavity near $d=1$;
- `2026-12-02-codex-solve-wave3.md`: the binomial-mixture and routing dead ends;
- `2026-12-03-codex-attack-deletion.md` and `2026-12-05-gemini-4-neon-triple-runs-and-debruijn.md`:
  fragmentation allowances that do not vanish as the branch parameters coalesce;
- `2026-12-03-codex-next-deletion.md`, Claim 3: the enclosure audit at moderate $d$.

None of them proves a Jensen inequality for $C$ itself in any regime.

## Claims

Notation:
- $\log=\log_2$ throughout.
- $\phi(d)=1+d\log d-A_1d+A_2d^2$, with $A_1\approx1.15416377$ and $A_2\approx1.67814594$
  as in KM.
- $M=\max(d_1,d_2)$.
- The Jensen defect is
  $\Delta(d_1,d_2,t)=tC(d_1)+(1-t)C(d_2)-C(td_1+(1-t)d_2)$. Convexity means $\Delta\ge0$.

**Input (KM, Theorem 1.1).** For every $\varepsilon>0$ there are $\kappa_\varepsilon$ and
$\delta_\varepsilon$ with $|C(d)-\phi(d)|\le\kappa_\varepsilon d^{3-\varepsilon}$ for
$0<d\le\delta_\varepsilon$. KM do not evaluate the constants (their Remark 1.2), so every
constant below is ineffective.

1. **[proved]** (Abstract transfer lemma.) Let $F=\psi+E$ on $(0,\delta]$. Suppose
   $\psi''(x)\ge a/x+b$ there, with $a>0$ and $b\ge0$, and $|E(x)|\le\kappa x^\beta$ with
   $\beta>0$. Then for $d_1,d_2\in(0,\delta]$ and $t\in[0,1]$,
   $$\Delta_F\ \ge\ t(1-t)(d_1-d_2)^2\Big(\frac{a}{2M}+\frac b2\Big)-2\kappa M^{\beta}.$$

2. **[proved]** (Coarse convexity near zero; conditional only on the published KM
   theorem.) Fix $\varepsilon\in(0,1)$. Set $\kappa=\kappa_\varepsilon$ and
   $K=8\kappa\ln2$. Then for all $d_1,d_2\in(0,\delta_\varepsilon]$ and $t\in[0,1]$ with
   $t(1-t)(d_1-d_2)^2\ge K M^{4-\varepsilon}$,
   $$\Delta(d_1,d_2,t)\ \ge\ \frac{t(1-t)(d_1-d_2)^2}{4\ln2\,M}+A_2t(1-t)(d_1-d_2)^2 .$$
   This is strictly positive when $d_1\ne d_2$ and $0<t<1$. The frozen statement's Jensen
   inequality therefore holds, strictly, for all such triples.

3. **[proved]** (Scale-free form.) For every $\rho\in[0,1)$ and $\eta\in(0,\tfrac12]$ there
   is $\delta>0$ such that $\Delta(d_1,d_2,t)>0$ whenever $0<d_1\le\rho d_2\le\rho\delta$
   and $t\in[\eta,1-\eta]$. In words, chords near $0$ whose endpoints differ by a fixed
   factor all satisfy Jensen. The same holds for chords from $d_1=0$ with $C(0):=1$:
   $1-C(sd)\ge s\,(1-C(d))$ for $d\le\delta$ and $s\in[\eta,1-\eta]$. So the loss $1-C(d)$
   is star-shaped at $0$ in this coarse sense.

4. **[proved]** (Approximate convexity.) Let $\widehat C$ be the greatest convex minorant of
   $C$ on $(0,\delta]$. For $\delta\le\delta_\varepsilon$ small enough,
   $0\le C-\widehat C\le 2\kappa_\varepsilon d^{3-\varepsilon}$ there. Every Jensen defect
   also satisfies $\Delta\ge-2\kappa_\varepsilon M^{3-\varepsilon}$. A convexity violation
   inside $(0,\delta]$ is therefore bounded in two ways.
   - Its size is $O(M^{3-\varepsilon})$.
   - By Claim 2 it can live only on chords of width
     $|d_1-d_2|<\sqrt{K/(t(1-t))}\,M^{2-\varepsilon/2}$.

5. **[proved]** (Limit of the method.) Some function $g$ satisfies
   $|g(d)-\phi(d)|\le d^3$ on $(0,1)$ yet is not convex on $(0,\delta)$ for any $\delta>0$.
   Consequently no statement of the form "$C=\phi+O(d^{\beta})$" can imply convexity of $C$
   on any interval $(0,\delta)$, nor $C''(d)\sim1/(d\ln2)$. The threshold scale
   $M^{(1+\beta)/2}$ in Claims 1–2 is intrinsic to value-only information.

## Details

**Claim 1.** Put $q(x)=\psi(x)-\tfrac a{2M}x^2-\tfrac b2x^2$. On $[\min(d_1,d_2),M]$ we have
$q''\ge a/x-a/M\ge0$, so $q$ is convex there and its Jensen defect is $\ge0$. The Jensen
defect of $x\mapsto x^2$ is exactly $t(1-t)(d_1-d_2)^2$. Hence
$\Delta_\psi\ge t(1-t)(d_1-d_2)^2(\tfrac a{2M}+\tfrac b2)$. For the error part,
$|tE(d_1)+(1-t)E(d_2)-E(\bar d)|\le\kappa(tM^\beta+(1-t)M^\beta+M^\beta)=2\kappa M^\beta$.
This uses $\bar d\le M$ and the monotonicity of $x^\beta$. $\square$

**Claim 2.** Apply Claim 1 with $\psi=\phi$. Then $\phi''(x)=\frac1{x\ln2}+2A_2$, so
$a=1/\ln2$ and $b=2A_2>0$. Also $E=C-\phi$ and $\beta=3-\varepsilon$. The hypothesis gives
$2\kappa M^{3-\varepsilon}\le\frac{t(1-t)(d_1-d_2)^2}{4\ln2\,M}$. Subtracting this from the
curvature term $\frac{t(1-t)(d_1-d_2)^2}{2\ln2\,M}$ leaves the displayed bound. The constant
part and the linear part $-A_1d$ have zero Jensen defect. $\square$

**Claim 3.** In this regime $(d_2-d_1)^2\ge(1-\rho)^2d_2^2$ and $t(1-t)\ge\eta/2$, with
$M=d_2$. The condition of Claim 2 holds once
$d_2^{2-\varepsilon}\le\eta(1-\rho)^2/(2K)$. For the chord from $0$, set $C(0):=1=\phi(0)$, so that
$E(0)=0$; KM give $C(d)\to1$ as $d\downarrow0$, so this is the continuous extension. The
proof of Claim 1 runs unchanged with $d_1=0$. It needs no continuity of $C$ at interior
points. The reason is that $q$ is continuous on $[0,M]$ and convex on $(0,M]$, hence convex
on $[0,M]$. This yields $C((1-t)d_2)\le t+(1-t)C(d_2)$ under the same condition with
$\rho=0$, which is the stated inequality with $s=1-t$. $\square$

**Claim 4.** Put $\chi(x)=\phi(x)-\kappa x^{3-\varepsilon}$. Then
$\chi''(x)=\frac1{x\ln2}+2A_2-\kappa(3-\varepsilon)(2-\varepsilon)x^{1-\varepsilon}$, which is
$>0$ for $x\le\delta$ once $\delta$ is small. So $\chi$ is a convex minorant of $C$, and
$\chi\le\widehat C\le C\le\phi+\kappa x^{3-\varepsilon}=\chi+2\kappa x^{3-\varepsilon}$. The
defect bound is Claim 1 with the curvature term dropped. The width bound is the
contrapositive of Claim 2. $\square$

**Claim 5.** Take $g(d)=\phi(d)+d^3\sin(d^{-2})$, and write $u=d^{-2}$. A direct computation
gives
$$g''(d)=\frac1{d\ln2}+2A_2+6d\sin u-\frac6d\cos u-\frac4{d^3}\sin u .$$
At $d_k=(\pi/2+2\pi k)^{-1/2}\to0$ we have $\sin u=1$ and $\cos u=0$, so
$g''(d_k)=\frac1{d_k\ln2}+2A_2+6d_k-4d_k^{-3}<0$ for every $k\ge1$. The script checks
$k\le200$ numerically. Analytically, $4d^{-3}$ dominates the other terms for $d<0.36$. A
$C^2$ function with $g''<0$ at a point is strictly concave on a neighbourhood of that point,
hence not convex on $(0,\delta)$. The same construction with $d^{\beta}\sin(d^{-k})$, for $k$
large, works for every $\beta$. $\square$

## Verification

- **Code.** `code/km_coarse_convexity_check.py` (stdlib only, under 1 s) produced:
  - $A_1=1.15416377$ and $c_2=1.78628364$, recomputed from KM's series. Both match the
    quoted values. $A_2$ is quoted, not recomputed: the extracted formula for $c_3,c_4$ was
    too garbled to transcribe safely. Claims 2–4 use only $A_2\ge0$.
  - On a grid ($d_i=i/600$ with $i\le60$, and $t=k/20$), the exact Jensen defect of $\phi$
    divided by the Claim-1 lower bound has minimum $1.0048\ge1$.
  - $g''(d_k)<0$ for $k=1,\dots,200$, with maximum $-78.5$.
- **Self-check.** Every step above is elementary. The only external input is KM
  Theorem 1.1.
- **Version read.** I read arXiv:1104.5546v1, the only arXiv version (v2 and v3 return 404).
  I did not access the journal version (IEEE T-IT 59(10), 2013). The arXiv text states the
  rigorous matching upper and lower bounds to $O(d^{3-\varepsilon})$ (its Lemmas 4.1 and 4.6
  and the proof of Thm. 1.1). Claim 3 needs only the weaker error $O(d^{1+\alpha})$ for some
  $\alpha>0$, so it is robust to any weakening of the error term in revision.
- **In-place correction.**
  `hypotheses/synchronization-capacity-markov-exponential-convergence.md`, Intuition item 2,
  stated KM's error term as $O(d^{3/2-\varepsilon})$ and inferred
  "$C''_{\mathrm{del}}(d)\sim\frac1{d\ln2}>0$ near $d=0$". The published Theorem 1.1 has
  error $O(d^{3-\varepsilon})$ and an explicit $A_2d^2$ term. Claim 5 shows that the
  second-derivative inference does not follow from a value expansion. I replaced it with the
  rigorous coarse statement and a pointer here.
- **Review.** No independent reviewer.

## Dead ends

- **Local convexity near $0$ from the expansion.** Claim 5 shows this is impossible. Any
  finite expansion leaves oscillations of size $d^{3-\varepsilon}$ undetected, and those
  can carry curvature of size $d^{-k}$. Closing the microscopic regime
  $|d_1-d_2|\lesssim M^{2-\varepsilon/2}$ needs regularity input. One candidate is
  derivative bounds for $C$, for instance via an envelope-theorem argument on the optimal
  renewal source. Another is a structural argument; KM's source perturbation is analytic in
  $d$, but their converse controls only values.
- **Sup of convex functions.** I considered proving convexity of $I_X(d)$ for each fixed
  stationary source $X$, since a supremum of convex functions is convex. I did not pursue
  it. The fixed-block analogue fails: `2026-12-02-codex-open-entropy.md` and
  `2026-12-02-codex-solve-wave3.md` show strict concavity of block informations near $d=1$.
  I have no argument for or against the stationary-source version.

## Novelty check

- **Repository.** I read all nine prior attempts in `attempts/deletion-channel/`, the
  problem file, the frozen Lean statement and the related hypothesis file.
- **KM paper.** I grepped the KM arXiv text for "convex" and "concav": there are no
  occurrences.
- **Other literature.** I know of no paper stating a Jensen inequality for $C(d)$ in any
  regime other than the composition fact. That fact (Dalai 2011; also implied by channel
  composition) is that $C(d)/(1-d)$ is nonincreasing, i.e. Jensen on chords with one
  endpoint at $d=1$. This is from memory plus the references cited in prior attempts. I did
  not run a fresh web search beyond the KM paper.

The deduction is easy once posed, so the result is a modest partial result. Its value is
that it is a rigorous statement about the true capacity rather than a finite-block
surrogate, together with a proof that value expansions cannot go further.

## References

- Y. Kanoria and A. Montanari, "Optimal coding for the binary deletion channel with small
  deletion probability," IEEE Trans. Inf. Theory 59(10), 2013; arXiv:1104.5546v1,
  Theorem 1.1 and Remark 1.2.
- M. Dalai, "A new bound on the capacity of the deletion channel with high deletion
  probabilities," Proc. IEEE ISIT 2011.
- M. Mitzenmacher, "A survey of results for deletion channels and related synchronization
  channels," Probability Surveys, 2009.
- Prior attempts consulted:
  - `2026-07-19-claude-fable-5-finite-n-baseline.md`
  - `2026-07-21-claude-scheduled.md`
  - `2026-12-02-codex-cat-sync.md`
  - `2026-12-02-codex-open-entropy.md`
  - `2026-12-02-codex-solve-wave3.md`
  - `2026-12-03-codex-attack-deletion.md`
  - `2026-12-03-codex-next-deletion.md`
  - `2026-12-05-gemini-4-neon-triple-runs-and-debruijn.md`
  - `2026-12-06-claude-opus-5-5-small-survival-gain-check.md`
