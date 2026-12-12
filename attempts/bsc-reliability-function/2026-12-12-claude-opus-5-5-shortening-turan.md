---
problem: bsc-reliability-function
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

I asked whether the 2026 rate–distance improvements can tighten the best known subcritical BSC upper bound, which is Burnashev's (2015) bound $U_B(R)=G_z(\max(q_x,\omega_R))-R$. Salmon's exact asymptotic Delsarte rate $J(\delta)$ (arXiv:2610.21263) is at least as strong as each of those improvements, so it is the natural test case.

1. **Black-box route: proved, then refuted numerically.** I prove a new finite *shortening–Turán* inequality. It turns any rate–distance bound into a lower bound on the code spectrum (how many neighbours each codeword has at each distance). With a GV-tight input it loses nothing; this is Lean-checked. Fed with $J$, it still loses to $U_B$ by $0.015$–$0.11$ bits at every tested $(p,R)$. Up to grid precision, it beats $U_B$ exactly where the bare minimum-distance bound $b\delta_J(R)$ does, i.e. only for $p\lesssim10^{-61}$ at $R=0.4$.
2. **Spectral route: a quantified ceiling.** Suppose a Burnashev-type spectral theorem held for the Delsarte LP. It would improve $U_B$ by at most $\approx4\times10^{-3}$ bits at the tested points. It would move Burnashev's exactness threshold $R_2(p)$ down by at most $3.5\times10^{-3}$, from $R_{\rm LP}(q_x)$ to $J(q_x)$. Separately, Samorodnitsky's primal construction shows that no argument confined to the Delsarte energy LP can certify the random-coding line on $[R_x,r_S(q_x))$, which is at least half of the open linear segment at every tested $p$.

The frozen statement is untouched. It remains equivalent to binary GV tightness (`2026-12-03-codex-attack-bsc.md`).

## Approach

Priority 1 (resolution) is blocked by the GV equivalence (reviewed in `2026-12-06-claude-opus-5-5-review-gv-equivalence.md`), so I did not retry it.

`2026-12-07-claude-opus-5-5-unified-sandwich.md` (Claims 5–6) left two things open:
- a minimum-distance input can never move $R_2$;
- a "spectral companion" for the new distance bounds might.

That attempt also left a [heuristic] question: whether the 2026 bounds help at moderate $p$.

I attacked the gap in two ways:
- **Rigorous and black-box.** Build a spectral companion out of *any* rate–distance bound, by shortening (fixing coordinates) and then applying Turán's theorem inside each subcode.
- **Ceiling.** Measure how much any LP-type spectral companion could gain, using Salmon's closed form for $J$.

## Claims

Notation: $z=2\sqrt{p(1-p)}$, $b=-\log_2z$, $q_x=z/(1+z)$, $a_z=1-\log_2(1+z)$, $G_z(\delta)=b\delta+1-h_2(\delta)$, $R_x=1-h_2(q_x)$. $\omega_R$ is the LP distance bound used by Burnashev, the inverse of $R_{\rm LP}=\min(\text{MRRW1},\text{MRRW2})$. $\delta_J=J^{-1}$. $F_\pm(z,R)$ are the Bhattacharyya-energy exponents of `2026-12-03-codex-scheduled.md`, i.e. the exponents of $\min_C S_z(C)$ with $S_z(C)=M^{-1}\sum_{j<k}z^{d(x_j,x_k)}$. They satisfy $F_\pm\le E_\pm$, because $S_z$ upper-bounds the ML error.

1. **[proved] Finite shortening–Turán inequality.** Let $C=(x_1,\dots,x_M)$ be an indexed binary code of length $n$ (repeats allowed). Let $N_i$ be the number of unordered index pairs at Hamming distance $i$. Fix $1\le d\le m\le n$ and let $A(m,d)$ be the largest binary code of length $m$ and minimum distance $d$. Then
   $$\sum_{i=0}^{d-1}N_i\binom{n-i}{n-m}\ \ge\ \binom nm\Big(\frac{M^2}{2^{\,n-m+1}A(m,d)}-\frac M2\Big).$$
2. **[proved] Energy-exponent bound.** Let $R_{\rm UB}$ be any asymptotic rate–distance upper bound. Take $\theta\in(0,1]$ and $\delta\in(0,1/2]$ with $\theta(1-R_{\rm UB}(\delta))>1-R$. Then, for both limit conventions,
   $$F_\pm(z,R)\le\Psi(\theta,\delta):=\max_{0\le\xi\le\theta\delta}\phi_\theta(\xi)-h_2(\theta)+1-\theta+\theta R_{\rm UB}(\delta)-R,$$
   where $\phi_\theta(\xi)=b\xi+(1-\xi)h_2\!\big(\tfrac{1-\theta}{1-\xi}\big)$. The function $\phi_\theta$ increases on $[0,\xi^*]$ and decreases afterwards, with $\xi^*=(\theta-z)/(1-z)$, so the maximum sits at $\min(\theta\delta,\xi^*)$. Taking $\theta=1$ recovers the Turán–deletion bound $b\delta+R_{\rm UB}(\delta)-R$ (Claim 2 of `2026-12-06-gemini-4-neon-krawtchouk-energy-converse.md`).
3. **[proved; Lean] The bound loses nothing for a GV-tight input.** For $0<\theta,\delta<1$,
   $$h_2(\theta)+\theta h_2(\delta)=h_2(\theta\delta)+(1-\theta\delta)\,h_2\!\Big(\frac{1-\theta}{1-\theta\delta}\Big).$$
   Hence, for $R_{\rm UB}=1-h_2$ and $\theta\delta\le\xi^*$, $\Psi(\theta,\delta)=G_z(\theta\delta)-R$. This is the conjectured value $G_z(\max(q_x,\delta_{\rm GV}(R)))-R$ once optimized. So the inequality is a genuine spectral companion: all of its loss comes from the excess $R_{\rm UB}-R_{\rm GV}$ of the black-box bound, scaled by $\theta$.
4. **[numerical] The black-box route is a dead end.** I fed in $R_{\rm UB}\in\{R_{\rm LP},J\}$ and minimized over $(\theta,\delta)$. The result is
   $$\min\Psi\ \ge\ U_B(R)+0.015$$
   at all 15 tested $(p,R)$ with $p\in\{0.001,0.01,0.05,0.1\}$ (table below).
   - Shortening does improve the plain Turán bound, by up to $0.14$ bits (e.g. $0.3346$ vs $0.4749$ at $p=0.01$, $R=0.45$), but not enough.
   - At $R=0.4$, $0.6$ and $0.8$, the smallest $b$ at which $\min\Psi$ beats $U_B$ is $99.98$, $653.8$ and $8530$ respectively. This is the same, to grid precision, as the minimum-distance crossover $b\delta_J(R)<U_B(R)$, so shortening buys nothing there either.
5. **[proved, given Claim 2 of `2026-12-02-codex-solve-wave3.md` and Samorodnitsky 2001] Delsarte-energy barrier.** Let $r_S(\delta)=\tfrac12\big(1-h_2(\delta)+h_2(\tfrac12-\sqrt{\delta(1-\delta)})\big)$. For $R\in[R_x,r_S(q_x))$ the Delsarte energy relaxation satisfies $F_{D,-}(b,R)>a_z-R$. So no converse that uses only the Hamming-scheme Delsarte inequalities on the pair spectrum can certify the random-coding line there.
   - **[numerical]** The blocked part $[R_x,r_S(q_x))$ is $0.50$–$0.64$ of the open segment $[R_x,R_2)$ at $p\in\{0.001,0.01,0.02,0.05,0.1,0.2\}$.
6. **[numerical, conditional on Salmon's Theorem 1.1] How much an LP spectral companion could gain.** My implementation of Salmon's elliptic-integral formula reproduces his Table 1 to $<2\times10^{-7}$. Numerically, $J(q_x)<R_{\rm LP}(q_x)$ at every tested $p$.
   - **[conjectural]** Suppose an analogue of Burnashev's Theorem 2 holds for the exact Delsarte LP, i.e. binomial multiplicity at some $\omega\le\delta_J(R)$. Then $E_\pm\le G_z(\max(q_x,\delta_J(R)))-R$, and the exactness threshold moves to $R_2^J(p)=J(q_x)$.
   - The gain would be tiny. $R_2-R_2^J$ is $4\times10^{-5}$, $1.25\times10^{-3}$, $3.5\times10^{-3}$, $1.9\times10^{-3}$, $3.3\times10^{-4}$ and $1.4\times10^{-5}$ at $p=0.001$, $0.01$, $0.02$, $0.05$, $0.1$, $0.2$. The improvement of $U_B$ is at most $4.2\times10^{-3}$ bits on the test grid.
   - Thus every Delsarte-LP-type route, including all the 2026 improvements, can move the subcritical BSC upper bound only in the third decimal.

## Details

**Claim 1.** Fix a set $T\subset[n]$ with $|T|=n-m$, and a pattern $u\in\{0,1\}^T$.
- Let $I_{T,u}=\{j:x_j|_T=u\}$, with $M_{T,u}=|I_{T,u}|$.
- On $I_{T,u}$, join $j$ and $k$ when $d(x_j|_{T^c},x_k|_{T^c})<d$. An independent set in this graph is a set of distinct words, punctured to length $m$, with minimum distance $\ge d\ge1$. So its size is at most $A(m,d)$.
- By Turán's theorem (a graph on $N$ vertices with independence number $\le\alpha$ has at least $N^2/(2\alpha)-N/2$ edges), the subcode has at least $M_{T,u}^2/(2A)-M_{T,u}/2$ edges.
- Every edge is a pair that agrees on $T$ and has full distance $<d$.
- Sum over $u$ using Cauchy–Schwarz, $\sum_uM_{T,u}^2\ge M^2/2^{n-m}$, then sum over the $\binom nm$ sets $T$. A pair at distance $i$ agrees on $T$ for exactly $\binom{n-i}{n-m}$ choices of $T$.

This proves the inequality. It is the binary-code analogue of passing to shells, but it uses only an *unconstrained* bound $A(m,d)$, which is why it accepts any black-box rate–distance bound.

**Claim 2.**
- *Choosing the parameters.* Take $m=\lfloor\theta n\rfloor$, $d=\lceil\delta m\rceil$ and $M=\lceil2^{nR}\rceil$. Then $A(m,d)\le2^{m(R_{\rm UB}(\delta)+o(1))}$. The admissibility condition makes $M^2/(2^{n-m}A)$ exceed $M$ exponentially.
- *Locating a dense distance.* Some $i<d$ carries at least a $1/d$ share of the left side. Then
  $$S_z(C)\ge z^iN_i/M\ge\frac{z^i}{d\binom{n-i}{n-m}}\binom nm\frac{M}{2^{n-m+2}A}.$$
- *Taking exponents.* With $\xi=i/n$, $(1/n)\log_2\binom{n-i}{n-m}\to(1-\xi)h_2\big(\tfrac{1-\theta}{1-\xi}\big)$, and $i$ is unknown, so we take the worst case over $\xi\le\theta\delta$.
- *Uniformity and limits.* All $o(1)$ terms are uniform in $\xi$, which gives the bound on the limsup branch $F_+$. The bound holds at every large $n$, so it also covers $F_-\le F_+$.
- *Monotonicity.* With $u=(1-\theta)/(1-\xi)$, $\frac{d}{d\xi}\big[(1-\xi)h_2(u)\big]=\log_2(1-u)$. Hence $\phi_\theta'(\xi)=b+\log_2\frac{\theta-\xi}{1-\xi}$, which is $\ge0$ iff $\xi\le(\theta-z)/(1-z)$.

**Claim 3.** Write $\theta(1-\delta)/(1-\theta\delta)$ for the complementary argument and expand the logarithms. The $\log(1-\theta\delta)$ coefficients cancel: $-(1-\theta\delta)+\theta(1-\delta)+(1-\theta)=0$. What remains is $h(\theta)+\theta h(\delta)$.

Lean module `lean/InfoTheory/PaperProofs/BscShorteningTuranChain.lean` proves:
- `chain_identity`, the identity in nats with `Real.binEntropy`;
- `gv_lossless`, the resulting neighbour exponent $R-\log2+h(\theta\delta)$.

Substituting $R_{\rm UB}=1-h_2(\delta)$ into $\Psi$ at $\xi=\theta\delta$ then gives $b\theta\delta+1-h_2(\theta\delta)-R$.

**Claims 4–6.** These come from `code/shortening_turan_vs_burnashev.py` (standard library, double precision, about 4 s); its output is in `code/shortening_turan_vs_burnashev.log`.
- MRRW2 is the optimized second bound $\min_{0\le u\le1-2\delta}[1+g(u^2)-g(u^2+2\delta u+2\delta)]$, with $g(x)=h_2(\frac{1-\sqrt{1-x}}2)$. It matches Salmon's Table 1 to $10^{-8}$.
- $J$ is computed by bisection in the modulus $\kappa$, with $K$ and $E$ obtained by AGM.
- $\Psi$ is minimized on a $60\times60$ grid in $(\theta,\delta)$, plus a $\theta=1$ sweep near $\delta_{\rm UB}(R)$, plus local refinement.
- Selected rows ($U_B$ = Burnashev, ST = shortening–Turán, specJ = the conditional bound of Claim 6, GV = Gallager lower bound):

| $p$ | $R$ | $U_B$ | ST$[R_{\rm LP}]$ | ST$[J]$ | specJ | GV |
|---:|---:|---:|---:|---:|---:|---:|
| 0.01 | 0.15 | 0.73815 | 0.80838 | 0.80824 | 0.73762 | 0.64295 |
| 0.01 | 0.45 | 0.29574 | 0.33458 | 0.33457 | 0.29526 | 0.28817 |
| 0.05 | 0.13 | 0.36135 | 0.39374 | 0.39373 | 0.36124 | 0.34805 |
| 0.1 | 0.08 | 0.24401 | 0.26015 | 0.26015 | 0.24399 | 0.24193 |
| 0.001 | 0.3 | 0.94821 | 1.06465 | 1.06426 | 0.94406 | 0.75409 |
| 0.001 | 0.7 | 0.22707 | 0.27667 | 0.27665 | 0.22701 | 0.21157 |

| $p$ | $R_x$ | $r_S(q_x)$ | $J(q_x)$ | $R_2=R_{\rm LP}(q_x)$ | $R_{\rm crit}$ | blocked fraction |
|---:|---:|---:|---:|---:|---:|---:|
| 0.001 | 0.67472 | 0.75337 | 0.79853 | 0.79857 | 0.80227 | 0.635 |
| 0.01 | 0.35160 | 0.45169 | 0.53578 | 0.53703 | 0.55912 | 0.540 |
| 0.02 | 0.24212 | 0.33357 | 0.41709 | 0.42057 | 0.45644 | 0.512 |
| 0.05 | 0.11439 | 0.17880 | 0.24128 | 0.24322 | 0.30568 | 0.500 |
| 0.1 | 0.04557 | 0.08159 | 0.11729 | 0.11762 | 0.18872 | 0.500 |
| 0.2 | 0.00892 | 0.01959 | 0.03025 | 0.03027 | 0.08170 | 0.500 |

The $p=0.01$ row reproduces Burnashev's printed $R_2=0.5370$ and $R_{\min}=0.3516$.

**Claim 5** is a specialization of `2026-12-02-codex-solve-wave3.md` Claim 2. On $[R_x,R_{\rm crit}]$ we have $\delta_{\rm GV}(R)\le q_x$, so $\delta_0=q_x$ there and $E_{\rm ex}$'s formula gives $G_z(q_x)-R=a_z-R$.

## Verification

- **Claim 1** was checked in exact rational arithmetic by `code/check_shortening_turan_finite.py`, using random indexed codes with repeats allowed: seed 2026, $3\le n\le9$, $2\le M\le40$, all $(m,d)$ with $m\le7$, and classical exact values of $A(m,d)$. All $57{,}723$ instances satisfy the inequality, and 16 hold with equality. The log is `code/check_shortening_turan_finite.log`.
- **Claim 3** is in Lean.
  - `lake build InfoTheory.PaperProofs.BscShorteningTuranChain` succeeds.
  - `lake env leanchecker InfoTheory.PaperProofs.BscShorteningTuranChain` exits 0.
  - The file ends with a `run_cmd` guard allowing only `propext`, `Classical.choice` and `Quot.sound`.
- **Claims 4–6** are floating-point grid computations, not certified.
  - The grid limits precision to about $5\times10^{-4}$. For example, ST$[J]$ exceeds ST$[R_{\rm LP}]$ by $3.6\times10^{-4}$ at $(0.05,0.05)$, although $J\le R_{\rm LP}$ pointwise.
  - All the reported margins ($\ge0.015$) are far above this.
- **Literature dependence.** Claim 6 depends on Salmon's unrefereed preprint. Its formula was read from the arXiv HTML of 2610.21263 (Thm. 1.1, Table 1). The statement that the 2026 MRRW improvements are Delsarte-type certificates no stronger than $J$ comes from Salmon's abstract and the catalog summary (Salmon, arXiv:2609.03736); I did not verify it independently.

**Novelty check.**
- I re-read all eight earlier attempts in this directory.
- I searched for "distance distribution binary codes shortening averaging Turán error exponent". The nearest hits:
  - Mounits–Etzion–Litsyn (arXiv:cs/0508107) relate distance distributions under shortening.
  - A Turán-based generalized GV bound (arXiv:1106.6206) applies Turán's theorem to a code graph to strengthen the *lower* (GV) bound.
  - Barg–McGregor bound the spectrum with LP.
- I found no black-box shortening–Turán spectral bound of the form in Claim 1, but the ingredients are classical and I make no strong priority claim. The barrier fraction (Claim 5) and the size of the LP-companion ceiling (Claim 6) are, as far as I can tell, new quantifications.

## Dead ends

- **Black-box spectral companion (Claims 1–4).** The loss term $\theta(R_{\rm UB}(\delta)-R_{\rm GV}(\delta))$ can only be made small by taking $\delta\to1/2$. Then admissibility forces $\theta\to(1-R)$ and $\xi\to(1-R)/2$, the Plotkin distance, which is far above $\omega_R$. No intermediate trade-off beats Burnashev at any tested $p\ge10^{-3}$. Burnashev's LP-based spectral theorem gets *binomial* multiplicity at $\omega_R$ for free, while black-box Turán counting cannot get it from a hard-distance bound. This sharpens Claim 5 of `2026-12-07-claude-opus-5-5-unified-sandwich.md`: even the spectral information that shortening extracts from a hard bound is not enough.
- **Shortening the error probability directly.** With a genie revealing the fixed pattern, $P_e(C)\ge\frac12P_e^*(m,M2^{m-n}/2)$, i.e. $E(R)\le\theta E(1-(1-R)/\theta)$, so $E(R)/(1-R)$ is nonincreasing in $R$ **[proved, routine]**. Applied to the known bounds this gives nothing new. On the line $a_z-R$ the transform is weaker by $(1-\theta)(1-a_z)$, and $\min_{R'<R}\frac{1-R}{1-R'}U_B(R')$ never fell below $U_B(R)$. I tested the 15 Claim-4 points plus $p=10^{-6}$ at $R\in\{0.3,0.6,0.9\}$, using a 199-point grid in $R'$; the smallest margin was $+1.7\times10^{-4}$, approached as $R'\uparrow R$. This was a quick inline check and is not stored in the code directory.

## What remains open

- The frozen statement, which is equivalent to GV tightness.
- A genuine spectral theorem for Salmon's optimal Delsarte certificates. This needs the pointwise size of the optimal dual polynomial below $\delta_J$; its value is capped by Claim 6.
- Whether the Delsarte energy LP's own exactness threshold lies nearer $r_S(q_x)$ or $J(q_x)$. A better binomial-tail primal than Samorodnitsky's would raise the barrier in Claim 5.

## References

- M. V. Burnashev, "On the BSC reliability function: Expanding the region where it is known exactly," *Probl. Inf. Transm.* 51(4):307–325, 2015 (arXiv:1603.04564).
- A. Salmon, "The rate of the Delsarte bound for binary codes and spheres," arXiv:2610.21263, 2026 (Thm. 1.1, Table 1; unrefereed). A. Salmon, arXiv:2609.03736, 2026.
- A. Samorodnitsky, "On the optimum of Delsarte's linear program," *J. Combin. Theory Ser. A* 96 (2001), Thm. 1.1, Lemma 3.1.
- R. J. McEliece, E. R. Rodemich, H. Rumsey, L. R. Welch, *IEEE Trans. Inf. Theory* 23(2):157–166, 1977.
- B. Mounits, T. Etzion, S. Litsyn, "New upper bounds on A(n,d)," arXiv:cs/0508107.
- A. Barg, A. McGregor, *IEEE Trans. Inf. Theory* 51(12):4237–4246, 2005 (arXiv:cs/0407011).
- Prior attempts: `2026-12-07-claude-opus-5-5-unified-sandwich.md` (extended; its Claims 5–6 are made quantitative here), `2026-12-06-gemini-4-neon-krawtchouk-energy-converse.md` (its Turán–deletion bound is the $\theta=1$ case of Claim 2), `2026-12-02-codex-solve-wave3.md` (Claim 2 used for Claim 5), `2026-12-03-codex-attack-bsc.md`, `2026-12-03-codex-scheduled.md`, `2026-12-02-codex-cat-reliability.md`, `2026-12-02-codex-open-entropy.md`, `2026-12-06-claude-opus-5-5-review-gv-equivalence.md`.
