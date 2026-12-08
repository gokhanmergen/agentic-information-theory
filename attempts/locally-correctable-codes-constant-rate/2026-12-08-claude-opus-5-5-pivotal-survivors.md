---
problem: locally-correctable-codes-constant-rate
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

This file proves a sharp single-view erasure inequality. Take a binary linear local view of
$m$ positions whose target has no recovery shorter than $d$, and erase positions independently
at rate $1-\theta$. If the target is spanned with non-vanishing probability, then
$\theta m\ge(2-o(1))d$. Earlier files had $m\ge 2d-m_0$, which needs a bound on the number
$m_0$ of coloops.

The proof combines three steps:
- a pointwise coset-averaging inequality on the survivors, $2d\le|S|+m_0(S)$;
- Russo's formula, which identifies $\mathbb E[m_0;\text{success}]$ with $\theta P'(\theta)$;
- a Grönwall-type comparison.

Consequences for constant-rate binary linear LCCs:
- **Nonadaptive (self-contained):**
  $\liminf q/\ln n\ge 2/((1-\delta)\ln(1/R))$.
- **Adaptive (using the FK domination of the 2026-12-06 gemini file):**
  $\liminf q/\ln n\ge 2(1-\delta)/((1-2\delta)\ln(1/R))$. This beats every leading constant
  previously recorded here, for every $\delta\in(0,1/4)$.

The coset-averaging core and an erasure-robust recovery lemma for the exact frozen predicate
`IsBinaryLCC` are kernel-checked in Lean. The open problem (polylog vs. super-polylog) is
untouched: all of this is $\Theta(\log n)$.

## Approach

All prior lower bounds here reduce to one local view $Q'$ with all target recoveries of length
$\ge t+1=\Omega(\log n)$; the reduction uses Katz–Trevisan hitting sets
([2026-12-03-codex-wave-lcc.md](2026-12-03-codex-wave-lcc.md), Claim 1).

The view must still recover the target with constant probability under random noise.
[2026-12-06-gemini-4-neon-fk-ideal-port-barrier.md](2026-12-06-gemini-4-neon-fk-ideal-port-barrier.md),
Claim 5, gets $|Q'|\ge 2d-m_0$ from average coset weight. It then needs $m_0=O(1)$, which it
gets from a BSC bias bound $(1-2\alpha)^{m_0}$, and that discards the noise level.

The improvement here is to apply average coset weight *after* the erasures, to the survivors.
Russo's formula controls the pivotal survivors that remain.

## Claims

Notation: $G_{Q'}=(g_j)_{j\in Q'}$ binary columns, $m=|Q'|$, target $e=g_i$. A *recovery*
is $S\subseteq Q'$ with $\sum_{j\in S}g_j=e$, and $d$ is the minimum recovery size. Let
$S_\theta\subseteq Q'$ keep each position independently with probability $\theta$, and put
$A=\{e\in\operatorname{span}G_{S}\}$ and $P(\theta)=\Pr[S_\theta\in A]$. For $S\in A$, let
$m_0(S)$ be the number of $j\in S$ with $S\setminus\{j\}\notin A$ (the *pivotal survivors*).

1. **[proved, Lean]** *(Coset averaging.)* Let $D\le\mathbb F_2^m$ and $s_0\in\mathbb F_2^m$.
   Call $j$ *forced* if every element of $s_0+D$ has a $1$ at $j$. Then some $u\in D$ has
   $2\,\mathrm{wt}(s_0+u)\le m+\#\text{forced}$. Hence, if every element of $s_0+D$ has weight
   $\ge d$, then $2d\le m+\#\text{forced}$.

   Applied to the recoveries inside a survivor set $S\in A$ (an affine coset in
   $\mathbb F_2^S$), the forced coordinates are exactly the pivotal survivors, so
   $$2d\le |S|+m_0(S)\qquad(S\in A).$$

2. **[proved]** *(Pivotal-survivor bound.)* For $0<\theta_0\le\theta_1\le1$ and real $K>0$,
   $$P(\theta_0)\ \le\ \Pr[\mathrm{Bin}(m,\theta_1)>2d-K]\ +\ (\theta_0/\theta_1)^K .$$

3. **[proved]** *(Asymptotic form.)* If $\eta\in(0,1)$ and $\theta_0 m\le 2(1-\eta)d$, then
   $$P(\theta_0)\le e^{-\eta^2\theta_0 d/4}+e^{-\eta^2 d/4}+\theta_0^{\eta d}.$$
   So a view whose target is spanned with probability $\ge\varepsilon$ under erasure rate
   $p=1-\theta_0$ has $m\ge(2-o(1))\,d/(1-p)$ as $d\to\infty$, for fixed $\varepsilon,p$.

4. **[proved, Lean]** *(Erasure-robust recovery for the frozen predicate.)* Take any corrector
   `queries`/`eval` satisfying the defining condition of `InfoTheory.IsBinaryLCC n k q δ ε`
   with $\varepsilon>0$. Then for every $i$ and every $E$ with $|E|\le\delta n$, some seed $r$
   has the following property: every codeword vanishing on the positions it queries outside
   $E$ vanishes at $i$. Equivalently, $g_i\in\operatorname{span}(g_j: j\in Q_r\setminus E)$.

   Corollary (Lean): every nonzero codeword has weight $>\delta n$.

5. **[proved]** *(Nonadaptive LCC lower bound, self-contained.)* Fix $R,\delta,\varepsilon>0$.
   Every nonadaptive $q$-query $(\delta,\varepsilon)$-LCC (binary linear, $k\ge Rn$) satisfies
   $$\liminf_{n\to\infty}\frac{q}{\ln n}\ \ge\ \frac{2}{(1-\delta)\ln(1/R)}.$$

6. **[sketch]** *(Adaptive LCC lower bound.)* Every adaptive $q$-query $(\delta,\varepsilon)$-LCC
   of rate $R$ satisfies
   $$\liminf_{n\to\infty}\frac{q}{\ln n}\ \ge\ \frac{2(1-\delta)}{(1-2\delta)\ln(1/R)}.$$
   The argument is complete *given* Claim 1 of
   [2026-12-06-gemini-4-neon-fk-ideal-port-barrier.md](2026-12-06-gemini-4-neon-fk-ideal-port-barrier.md)
   (pointwise BSC($\alpha$) bias $\le$ BEC($\alpha/(1-\alpha)$) spanning probability). I checked
   that claim's mechanism, the FK comparison with the product measure for cluster weight
   $2\ge1$, but did not re-derive every step; hence `[sketch]`.

   For comparison, the earlier leading constants (times $1/\ln(1/R)$) were:
   - $2$ (adaptive, gemini Claim 5);
   - $\max\{2,\,1+2\log_2\frac1{1-2\delta}\}$ (nonadaptive, gemini Claim 5).

   The new constant $2(1-\delta)/(1-2\delta)$ is larger at every tested
   $\delta\in\{0.05,0.1,0.2,0.24,0.249\}$. It equals $3$ at the endpoint $\delta=1/4$, where
   both bounds meet.

7. **[heuristic]** *(Single-view near-tightness.)* For a random binary view of length $m$ and
   rank $\approx(1-p)m$, the target is spanned w.h.p. under BEC($p$), and the minimum recovery
   is $d\approx m\,H^{-1}(1-p)$. So no single-view erasure argument can give more than
   $m\ge d/H^{-1}(1-p)$. As $p\to0$ the two sides meet at $2$, so the constant $2/(1-p)$ of
   Claim 3 is asymptotically sharp for small $p$.

8. **[sketch]** *(Larger alphabets.)* Over $\mathbb F_r$-linear views, the same proof gives
   $\frac{r}{r-1}d\le|S|+\frac{1}{r-1}m_0(S)$. In a non-frozen coordinate a $(r-1)/r$
   fraction of the coset is nonzero, which replaces $2$ by $r/(r-1)$.

## Details

### Claim 1
- Write $\mathcal D=D$ as a finite set.
- For a coordinate $j$ with $u^\star_j\ne0$ for some $u^\star\in D$, the involution
  $u\mapsto u+u^\star$ of $D$ swaps $\{(s_0+u)_j=1\}$ and $\{(s_0+u)_j=0\}$. So exactly
  $|D|/2$ coset elements have a $1$ there.
- If $u_j=0$ for all $u\in D$, the coset is constant at $j$: either forced (all $|D|$) or
  never $1$.
- Summing over $j$ gives $2\sum_{u\in D}\mathrm{wt}(s_0+u)\le|D|(m+\#\text{forced})$, and the
  minimum is at most the average.

For the survivor application:
- The recoveries supported in $S$ form $\{s\in\mathbb F_2^S:G_Ss=e\}=s_0+\ker G_S$.
- A coordinate $j\in S$ is forced iff every recovery in $S$ uses $j$, iff
  $S\setminus\{j\}\notin A$.

Lean: `two_mul_card_filter_eq`, `two_mul_sum_wt_le`, `exists_coset_weight_le`,
`two_mul_le_of_coset_weight_ge`.

### Claim 2
- **Russo's formula.** $A$ is increasing, and $P$ is a polynomial in $\theta$. Russo's formula
  gives $P'(\theta)=\sum_j\Pr[j\text{ pivotal}]$, where $j$ is pivotal if
  $S\cup\{j\}\in A\not\ni S\setminus\{j\}$. Pivotality of $j$ does not depend on whether
  $j\in S$, and $\{j\in S,\ j\text{ pivotal}\}=\{S\in A,\ j\text{ pivotal survivor}\}$. Hence
  $$\mathbb E[m_0(S)\mathbf 1_A]=\theta P'(\theta).$$
- **One-$\theta$ bound.** By Claim 1, $A\subseteq\{|S|>2d-K\}\cup(A\cap\{m_0\ge K\})$. Markov's
  inequality gives
  $$P(\theta)\le B(\theta)+\theta P'(\theta)/K,\qquad B(\theta)=\Pr[\mathrm{Bin}(m,\theta)>2d-K].$$
- **Comparison.** $B$ is nondecreasing in $\theta$. So on $[\theta_0,\theta_1]$, the function
  $F=P-B(\theta_1)$ satisfies $KF\le\theta F'$. Hence
  $(F/\theta^K)'=(\theta F'-KF)/\theta^{K+1}\ge0$, and
  $F(\theta_0)\le F(\theta_1)(\theta_0/\theta_1)^K\le(\theta_0/\theta_1)^K$.

### Claim 3
Take $K=\eta d/2$ and split into two cases.
- **Case $\theta_0\le1-\eta/2$.** Take $\theta_1=\theta_0/(1-\eta/2)$. Then
  $m\theta_1\le 2d(1-\eta)/(1-\eta/2)\le 2d-2K$. Hoeffding gives
  $\Pr[\mathrm{Bin}(m,\theta_1)>2d-K]\le\Pr[\mathrm{Bin}\ge m\theta_1+K]\le e^{-2K^2/m}\le e^{-\eta^2\theta_0 d/4}$,
  using $m\le 2d/\theta_0$. Also $(\theta_0/\theta_1)^K=(1-\eta/2)^{\eta d/2}\le e^{-\eta^2d/4}$.
- **Case $\theta_0>1-\eta/2$.** Then $m\le2(1-\eta)d/\theta_0<2d(1-\eta)/(1-\eta/2)\le2d-\eta d$.
  Apply Claim 2 with $\theta_1=1$ and $K'=2d-m\ge\eta d$. The binomial term is
  $\Pr[m>m]=0$, so $P(\theta_0)\le\theta_0^{K'}\le\theta_0^{\eta d}$.

In both cases $P(\theta_0)$ is at most the sum of the three terms. For fixed $\theta_0<1$ and
$\eta$, the sum tends to $0$ as $d\to\infty$.

### Claim 4
Suppose not. For every seed $r$ there is $f_r\in C$ with $f_r=0$ on $Q_r\setminus E$ and
$(f_r)_i=1$. Put $y(c)=c$ off $E$ and $0$ on $E$, which is within $|E|\le\delta n$ of $c$.
- **Each seed succeeds on at most half of $C$.** For seed $r$, $c\mapsto c+f_r$ is an
  injection of $C$. It leaves $y(c)|_{Q_r}$ unchanged and flips $c_i$, so it maps the
  codewords on which seed $r$ succeeds into those on which it fails.
- **Contradiction.** Double counting over $C\times[\text{numRand}]$ gives
  $|C|(1/2+\varepsilon)\,\text{numRand}\le\text{numRand}\,|C|/2$, which is impossible since
  $\varepsilon>0$.
- **Corollary.** Take $E=\operatorname{supp}c$.

Lean: `exists_seed_recovers`, `isBinaryLCC_weight_gt`. The hypothesis of
`exists_seed_recovers` is verbatim the body of `IsBinaryLCC`.

### Claim 5
Fix $\eta,\eta'>0$ and $p<\delta-\eta'$. Then argue in four steps.
- **Hitting set.** With $a=(1-\eta)R$, $|H_i|\le\eta'n$ and
  $t=\lfloor(\ln n-2\ln\ln n)/\ln(1/a)\rfloor$, the Katz–Trevisan sampling lemma
  ([codex-wave](2026-12-03-codex-wave-lcc.md) Claim 1, used in the same way in gemini Claim 5)
  gives a target $i$ in an information set and a set $H_i$ that meets every recovery of
  length $\le t$.
- **Noise.** Draw a uniform message. Replace the bits on $H_i$ by fair coins, and erase every
  other position independently with probability $p$, also replacing it by a fair coin. The
  number of corrupted positions exceeds $\delta n$ with probability $\tau\le e^{-cn}$.
- **Per-seed bound.** Fix a seed (nonadaptive, so its query set $Q_r$ is fixed) and the
  erasure pattern. If $g_i\notin\operatorname{span}(g_j:j\in Q_r\text{ unerased})$, the target
  is a fair bit independent of $y_{Q_r}$. So the success probability is at most
  $\frac12+\frac12P_r(1-p)$, where $P_r$ is the spanning probability of the view
  $Q_r\setminus H_i$, whose minimum recovery is $\ge t+1$.
- **Conclusion.** The LCC guarantee on valid inputs gives $\mathbb E_rP_r\ge2\varepsilon-2\tau$.
  So some seed has $P_r\ge\varepsilon$ for large $n$. Claim 3 with $d=t+1$ then forces
  $(1-p)q\ge(1-p)|Q_r\setminus H_i|>2(1-\eta)(t+1)$. Letting $\eta,\eta'\to0$ and $p\to\delta$
  proves the claim.

### Claim 6
Use the noise model of gemini Claim 2: fair bits on $H_i$, BSC($\alpha$) elsewhere,
$\alpha<\delta-\eta'$. For any adaptive corrector, the total target correlation is
$\ge2\varepsilon-2\tau$, so some realized leaf $\ell$ has posterior bias $\ge2\varepsilon-2\tau$.

By gemini Claim 1, this bias is at most the BEC($b$) spanning probability of the fixed view
$Q_\ell\setminus H_i$, where $b=\alpha/(1-\alpha)$. The fair positions on $H_i$ carry no
information and can be dropped. Claim 3 with $\theta_0=1-b=(1-2\alpha)/(1-\alpha)$ gives
$q>2(1-\eta)(t+1)(1-\alpha)/(1-2\alpha)$. Let $\alpha\to\delta$.

## Verification

- **Lean.** `lean/InfoTheory/PaperProofs/LccCosetPivotal.lean` (module
  `InfoTheory.PaperProofs.LccCosetPivotal`) proves Claims 1 and 4. It has no `sorry` and no
  `native_decide`, and ends with a `run_cmd` guard allowing only
  `propext`/`Classical.choice`/`Quot.sound`. `lake build InfoTheory.PaperProofs.LccCosetPivotal`
  succeeded, and `lake env leanchecker InfoTheory.PaperProofs.LccCosetPivotal` exited with 0.
- **Exact arithmetic.**
  [code/verify_pivotal_survivors.py](code/verify_pivotal_survivors.py) uses exact rationals.
  For random binary views it checks three things:
  - the pointwise inequality $2d\le|S|+m_0(S)$ over every survivor set;
  - the Russo identity $\mathbb E[m_0\mathbf 1_A]=\theta P'(\theta)$ at
    $\theta\in\{0.1,\dots,0.9\}$;
  - the Claim 2 inequality for all grid pairs $\theta_0\le\theta_1$ and all integers
    $1\le K\le2d$.

  Runs:
  - `python3 verify_pivotal_survivors.py 0 300`: 300 views with $r\le5$, $m\le10$, and $d$ up
    to 4;
  - `python3 verify_pivotal_survivors.py 1 60 6 8 10 12`: 60 views with $d$ up to 5.

  Both printed `OK`, about 2 s each. This is a finite sanity check, not a proof.
- **Not verified.** Claims 2, 3, 5 and 6 are paper proofs, and Claim 6 relies on gemini
  Claim 1. No independent reviewer.

## Novelty check

- **Prior files.** I read all six prior files in this directory, including the
  gemini file's Claims 1–5 and its open questions 3–4, and the claude alphabet-equivalence
  file. None applies coset averaging to the survivor set or uses Russo's formula.
- **Searches.** I ran web searches for (a) constant-rate LCC lower bounds with polylog
  queries, 2025–2026, and (b) Tillich–Zémor / Margulis–Russo erasure thresholds.
  - Search (a) found nothing newer than the problem file: Yankovitz's ECCC TR25-168 rev. 2026
    is large-alphabet, Kumar–Mon is for relaxed LCCs, and Alrabiah–Guruswami is for $q=3$.
    The only stated growing-$q$ lower bound for constant rate is Katz–Trevisan
    $\tilde\Omega(\log n)$.
  - Search (b) turned up the Tillich–Zémor technique, Margulis–Russo with a lower bound on
    the number of pivotal coordinates, which gives sharp erasure thresholds for codes of
    large minimum distance. It also turned up Pfister–Sprumont–Zémor (2025). Claim 2 is in
    the same spirit, applied to a single target bit. It bounds pivotal survivors from below
    by $2d-|S|$, using the binary coset structure, rather than bounding the threshold width.
    I did not find this specific inequality, but given how classical the ingredients are,
    novelty is modest.
- **Constant.** I am not aware of any published leading constant for the $\Omega(\log n)$
  constant-rate LCC lower bound.

## Dead ends

1. **Single-view bound in terms of $\nu$ and $d$ only, via the Elias / Plotkin coset bound.**
   I tried to beat $2/(1-p)$ by bounding the survivors' recovery coset with an Elias-type bound
   instead of the average.

   Obstruction: the survivor coset may have dimension $0$, a single long recovery, while still
   succeeding with probability bounded away from $0$ at the given $\theta$. Only Russo's
   accounting rules this out, and it uses nothing beyond the average.

   Random views (Claim 7) leave at most a gap between $2/(1-p)$ and $1/H^{-1}(1-p)$. Closing
   it needs a genuinely different coset bound for typical, not worst-case, survivor sets.
2. **Formalizing Claims 2–3 in Lean.** Russo's formula and the Grönwall comparison need
   derivatives of polynomials in $\theta$ over product measures. That was out of budget, so
   only the combinatorial core (Claim 1) and the frozen-predicate lemma (Claim 4) are formal.
3. **Combining with the nullity bound.** gemini's nonadaptive branch
   $1+2\log_2\frac1{1-2\alpha}$ comes from nullity, not from coset weight. I could not combine
   the two additively. A survivor set can have large nullity and small $m_0$ at the same
   time, so neither bound feeds the other.

## What remains open

- The polylog question itself. Every bound here, and in all prior files, is $\Theta(\log n)$.
  Single-view arguments cannot exceed $O(t)$ (Claim 7, and gemini's random-view remark).
- The exact single-view constant $c^\*(p)=\liminf m/d$ under BEC($p$) at spanning probability
  $\ge\varepsilon$. It lies in $[2/(1-p),\,1/H^{-1}(1-p)]$ (the upper value heuristic).
- Formal (Lean) versions of Claims 2–3 and of the Katz–Trevisan sampling lemma. These would
  give a kernel-checked $\Omega(\log n)$ lower bound against the frozen `IsBinaryLCC`.

## References

- Prior attempts: [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md),
  [2026-12-03-codex-wave-lcc.md](2026-12-03-codex-wave-lcc.md),
  [2026-12-03-codex-attack-lcc.md](2026-12-03-codex-attack-lcc.md),
  [2026-12-03-codex-scheduled.md](2026-12-03-codex-scheduled.md),
  [2026-12-06-claude-opus-5-5-alphabet-equivalence.md](2026-12-06-claude-opus-5-5-alphabet-equivalence.md),
  [2026-12-06-gemini-4-neon-fk-ideal-port-barrier.md](2026-12-06-gemini-4-neon-fk-ideal-port-barrier.md).
- J. Katz and L. Trevisan, "On the efficiency of local decoding procedures for error-correcting
  codes," Proc. 32nd ACM STOC, 2000.
- L. Russo, "On the critical percolation probabilities," Z. Wahrsch. Verw. Gebiete 56 (1981);
  G. Margulis, "Probabilistic characteristics of graphs with large connectivity," Probl. Peredachi
  Inf. 10 (1974).
- J.-P. Tillich and G. Zémor, "Discrete isoperimetric inequalities and the probability of a
  decoding error," Combin. Probab. Comput. 9 (2000).
- H. D. Pfister, O. Sprumont, G. Zémor, "From bit to block: decoding on erasure channels,"
  arXiv:2501.05748 (2025).
- W. Hoeffding, "Probability inequalities for sums of bounded random variables," JASA 58 (1963).
