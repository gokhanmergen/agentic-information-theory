---
problem: list-decoding-capacity-binary-linear
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The frozen statement is still open. This attempt proves three things, all Lean-verified or exact.

1. The frozen `Statement` is equivalent to a fixed-list-size form. For every $c<h(p)$ and all
   large $L$, no linear code of rate $\ge 1-h(p)-c/L$ is $(p,L)$-list-decodable for large $n$.
   So the problem asks whether the linear $L$-list capacity gap satisfies
   $L\cdot\mathrm{gap}^{\mathrm{lin}}_L(p)\to h(p)$.
2. A first-moment barrier for ambient-space ensembles. Fix any ambient space $U\le\mathbb F_2^n$
   with codimension at most $\log_2|B|-\log_2(2(L+1))$. Draw a uniformly random $k$-dimensional
   subcode of $U$. Its expected number of ordered distinct $(L+1)$-lists is at least
   $2^{-(L+1)}(1-2^{L-k})\,|B|^{L+1}2^{-L(n-k)}$. This is the leading term for a uniformly
   random linear code. The proof is a discrete Jensen inequality for binomial coefficients over
   the cosets of $U$.
3. A consequence of item 2. No such ensemble, and no mixture of them, can be certified
   $(p,L)$-list-decodable by Markov's inequality unless $L\ge h(p)/\varepsilon-o(1/\varepsilon)$.
   So beating $h(p)/\varepsilon$ with structured ambient-space ensembles (the
   disjoint-check, cycle-space and ambient-subspace threads of earlier attempts) needs more than
   a first-moment argument.

## Approach

All earlier converse attempts stall on the same obstruction. Near capacity the average syndrome
fibre of the ball has size $2^{-\varepsilon n}$. Gemini's moment barriers formalize this:
`2026-12-06-gemini-4-neon-gv-reduction-barriers-ambient-list-size.md`, Claim 3. So a converse
for *every* linear code must find exponentially rare large fibres, and no method for that is
known. Even for arbitrary codes the best bound is $\Omega_p(\log(1/\varepsilon))$.

I therefore did two things.
- I pinned down the exact form of the question (Claim 1).
- I asked the opposite question: can a structured linear ensemble beat $h(p)/\varepsilon$?
  The ambient-subspace threads of the codex attempts (2026-12-03, -04, -05) and of the Gemini
  attempt, Claim 4, are candidate routes. Claim 2 shows that every uniform-in-ambient ensemble is
  at least as bad as the random linear code at the first-moment level.

## Claims

Notation: $B=B(0,r)$, $r=\lfloor pn\rfloor$, $S=|B|$. For a linear code $C$ let
$Y(C)=\sum_{O'\in\mathbb F_2^n/C}(|B\cap O'|)_{L+1}$, where $(x)_j$ is the falling factorial.
$Y(C)$ counts ordered $(L+1)$-tuples of distinct ball points that lie in one coset of $C$.
Translating each list to the ball around $0$ shows that $Y(C)>0$ exactly when $C$ is **not**
$(p,L)$-list-decodable.

1. **[proved]** (Lean: `InfoTheory.PaperProofs.ListDecodingLinearFixedList.statement_iff_fixedList`.)
   `Statement` holds if and only if the following holds. For all $p\in(0,1/2)$ and
   $0<c<h(p)$ there is $L_0$ such that for every $L\ge L_0$ there is $N$ such that, for all
   $n\ge N$ and all $k\ge(1-h(p)-c/L)n$, no binary linear $[n,k]$ code is
   $(p,L)$-list-decodable. Write $\rho^{\mathrm{lin}}_L(p)=\limsup_n\max\{k/n\}$ over such
   codes. Because the condition holds for every $c<h(p)$, `Statement` is equivalent to
   $\liminf_{L\to\infty}L\,(1-h(p)-\rho^{\mathrm{lin}}_L(p))\ge h(p)$ for every $p$. The step
   from the $N$-form to the $\limsup$-form is elementary and was not formalized. Li–Wootters
   (random linear codes, $L\le h/\varepsilon+2$) give the matching upper bound
   $\limsup_L L\cdot\mathrm{gap}_L\le h(p)$. So `Statement` is equivalent to
   $L\cdot\mathrm{gap}^{\mathrm{lin}}_L(p)\to h(p)$.
2. **[proved]** (Ambient first-moment bound.) Let $U\le\mathbb F_2^n$ have dimension $D$, put
   $M=2^{n-D}$ and $q=\lfloor S/M\rfloor$, and let $1\le L\le k\le D$. Let $C$ be uniform over
   the $k$-dimensional subspaces of $U$. Then
   $$\mathbb E[Y(C)]\ \ge\ (q)_{L+1}\,M\prod_{i=0}^{L-1}\frac{2^k-2^i}{2^D-2^i}.$$
   The combinatorial core is the inequality $M\binom{q}{L+1}\le\sum_O\binom{N_O}{L+1}$ whenever
   $\sum_O N_O\ge Mq$. It is Lean-verified as `card_mul_choose_le_sum_choose` and
   `card_mul_choose_avg_le`, using the discrete tangent line `choose_tangent`.
3. **[proved]** (Corollary: barrier.) Suppose in Claim 2 that $S\ge2(L+1)M$, that is,
   $\operatorname{codim}U\le\log_2 S-\log_2(2(L+1))$. Then
   $$\mathbb E[Y(C)]\ \ge\ 2^{-(L+1)}(1-2^{L-k})\,S^{L+1}2^{-L(n-k)}.$$
   The same bound holds for any mixture over such $U$. Suppose further that $k\ge L+1$ and
   $\mathbb E[Y]<1$. Then $L\,(n-k-\log_2S+1)>\log_2S-2$. With $n-k=(h(p)+\varepsilon)n$ and
   $\log_2S=nh(p)-O_p(\log n)$ (standard binomial estimate for $r=\lfloor pn\rfloor$), this forces
   $L>\frac{nh(p)-O_p(\log n)}{\varepsilon n+O_p(\log n)}\to h(p)/\varepsilon$.
   Markov's inequality applied to $Y$ cannot certify list size below the random-linear
   threshold, for any uniform-in-ambient ensemble.
4. **[heuristic]** Claim 3 is tight for $U=\mathbb F_2^n$ (Li–Wootters reach $h/\varepsilon+2$).
   Escaping it needs second-moment or alteration arguments, non-uniform ensembles such as LDPC,
   or explicit structure. In each case the extra structure must create *anti*-correlation
   between list configurations. By Silas (2026), LDPC codes do not do this.

## Details

**Claim 1.** ($\Rightarrow$) Take $\varepsilon_0$ from `Statement` and set
$L_0=\lfloor c/\varepsilon_0\rfloor+1$. For $L\ge L_0$ put $\varepsilon=c/L<\varepsilon_0$.
Then $\lfloor c/\varepsilon\rfloor=L$, so `Statement` at this $\varepsilon$ gives the fixed-$L$
claim. ($\Leftarrow$) Set $\varepsilon_0=c/(L_0+1)$. For $\varepsilon<\varepsilon_0$ let
$L=\lfloor c/\varepsilon\rfloor$. Then $L\ge L_0+1$ and $c/L\ge\varepsilon$, so
$k\ge(1-h-\varepsilon)n$ implies $k\ge(1-h-c/L)n$. The Lean proof is ~50 lines.

**Claim 2.** Write $Y(C)=\sum_{x}\mathbf 1[x_i-x_0\in C\ \forall i]$, summing over ordered
distinct tuples $x=(x_0,\dots,x_L)\in B^{L+1}$. Because $C\le U$, only tuples inside one coset of
$U$ contribute. There are $\sum_O(N_O)_{L+1}=(L+1)!\sum_O\binom{N_O}{L+1}$ such tuples, where
$N_O=|B\cap O|$ and $\sum_ON_O=S\ge Mq$.

For such a tuple let $V$ be the span of its differences, with $\dim V=d\le L$ and $V\le U$. The
number of $k$-subspaces of $U$ that contain $V$ is $\binom{D-d}{k-d}_2$. So
$$\Pr[V\le C]=\prod_{i<d}\frac{2^k-2^i}{2^D-2^i}.$$
Every factor lies in $(0,1]$, so this is at least the $L$-factor product.

Next comes the discrete Jensen step. For all naturals, the tangent line gives
$\binom{N}{j+1}\ge\binom{q}{j+1}+(N-q)\binom qj$. For $N\ge q$, induct upward using
$\binom{N+1}{j+1}-\binom N{j+1}=\binom Nj\ge\binom qj$. For $N<q$, induct downward in the same
way. Summing over the $M$ cosets and using $\sum_O(N_O-q)\ge0$ gives the bound.

**Claim 3.** Three estimates combine.
- $(q)_{L+1}\ge(q-L)^{L+1}\ge(S/M-L-1)^{L+1}\ge(S/(2M))^{L+1}$ when $S\ge2(L+1)M$.
- $\prod_{i<L}(2^k-2^i)/(2^D-2^i)\ge2^{-L(D-k)}\prod_{i<L}(1-2^{i-k})\ge2^{-L(D-k)}(1-2^{L-k})$.
- The factors $M^{-L}2^{-L(D-k)}$ multiply to $2^{-L(n-k)}$.

A mixture is a convex combination of bounds that are each at least the same quantity. The final
inequality comes from taking $\log_2$ of $S^{L+1}2^{-L(n-k)}<2^{L+1}/(1-2^{L-k})\le2^{L+2}$.

## Verification

- **Lean.** Module `lean/InfoTheory/PaperProofs/ListDecodingLinearFixedList.lean`.
  - Theorems: `statement_iff_fixedList` (on the frozen `Statement` and
    `ExistsBinaryLinearListDecodable`), `choose_tangent_above`, `choose_tangent_below`,
    `choose_tangent`, `card_mul_choose_le_sum_choose`, `card_mul_choose_avg_le`.
  - `lake build InfoTheory.PaperProofs.ListDecodingLinearFixedList` succeeds.
  - `lake env leanchecker InfoTheory.PaperProofs.ListDecodingLinearFixedList` exits 0.
  - A `run_cmd` guard admits only `propext`, `Classical.choice` and `Quot.sound`. The proofs
    use no `sorry` and no `native_decide`.
- **Exact check of Claim 2.** `code/ambient_ensemble_first_moment.py` (log:
  `code/ambient_ensemble_first_moment.log`) uses exact rationals. It enumerates every
  $k$-dimensional subspace of a random $D$-dimensional $U$ and checks the inequality for
  30 cases with $n\le8$, $D\in\{4,5,6\}$, $r\le3$ and $L\le3$. All 30 pass.
- **Not formalized.** The Gaussian-binomial probability $\Pr[V\le C]$ and the asymptotic algebra
  of Claim 3 are not formalized. Both are standard.

## Dead ends

1. **Linear "subcube" lists.** If $C$ contains $t$ codewords with disjoint supports and weights
   $w_i$, centre $y$ at half of each support. Then all $2^t$ sums lie within
   $\sum_i\lceil w_i/2\rceil$ of $y$, so the list size is at least $2^t$ at that radius
   (**[proved]**, elementary). Near capacity this is useless.
   - Disjoint codewords have weight at least the minimum distance, which is linear in $n$, so
     only $t=O_p(1)$ fit inside radius $pn$.
   - More generally, a $t$-dimensional subcode lies in a radius-$pn$ ball only if its support is
     at most $2pn$.
   - Random codes have $d_t/n\to1-R=h(p)+\varepsilon>2p$, so subspace configurations never drive
     the $h/\varepsilon$ lists. Those lists come from general-position configurations.
2. **Blinovsky's shell argument with linearity.** Averaging puts exponentially many codewords on
   a shell of radius about $p+\varepsilon/h'(p)$. Moving to the majority centre gains only
   $\Pr[\mathrm{Bin}(L+1,\lambda)>(L+1)/2]=e^{-\Theta_p(L)}$, which gives only
   $L\gtrsim\log(1/\varepsilon)$. Linearity adds nothing inside the shell, because sums of shell
   codewords leave the shell. **[heuristic]**
3. **A GV-conditional reduction for standard list decoding**, in the style of Gemini's Claim 2.
   - At centre $0$, standard decodability only bounds the number of codewords of weight
     $\le pn$. That gives subcode distance $>p$, and GV allows
     $p+\varepsilon/h'(p)>p$.
   - Exponentially many "random-like" codewords of weight $(p+\eta)n$ do not form
     $(L+1)$-lists with $0$. A centre of weight $pn$ would have to meet each of them in half its
     support, but random overlaps are only $p(p+\eta)n$.
   - So no subcode-distance reduction of standard list decoding to GV seems available.
     **[heuristic]**
4. **Hölder on the fibres of a fixed code.** $\sum_sN_s^{L+1}\ge S^{L+1}2^{-Lm}$, but the
   diagonal term $S$ dominates, consistent with Gemini's Claim 3. Falling factorials remove the
   diagonal. The convex extension $g(x)=(x)_{L+1}\mathbf 1[x\ge L]$ then gives
   $2^m g(S/2^m)=0$, because $S/2^m<1$ below capacity. So Jensen yields something only when
   coset averages are large. That is the ambient situation of Claim 2, never the code itself.
5. **An apparent win from ambient spaces, refuted.** I first guessed that random subcodes of a
   disjoint-check kernel $U$ might have all-centres lists of about $F_U(p)/\varepsilon'$. Here
   $F_U=h+\Delta-a$ is the exponent of $|U\cap B|$ and $\varepsilon'$ is the gap to
   $R_*(U)$. That would beat $h/\varepsilon$ when $\varepsilon\gg\rho^w$. Summing the
   configuration counts over the $2^{(1-D)n}$ cosets instead gives a threshold
   $h/(\varepsilon-\Delta_{\mathrm{eff}})\ge h/\varepsilon$, and Claim 2 is the rigorous version
   of this. The open item 3 of the Gemini attempt (all-centres $O(1/\varepsilon)$ lists in
   ambient spaces) therefore cannot give *better* than $h/\varepsilon$ through a first-moment
   argument.

## Novelty check

- **Prior attempts read.** Everything in `attempts/list-decoding-capacity-binary-linear/`
  (2026-11-28 through 2026-12-06), including the claude disjoint-checks exact-counts file and the
  Gemini GV-reduction/barriers file. None of them states the fixed-$L$ equivalence or a
  lower bound on the ensemble first moment.
- **Literature.**
  - Guruswami–Narayanan (arXiv:1202.6086).
  - Li–Wootters (arXiv:1801.07839).
  - GLMRSW (arXiv:2004.13247).
  - Mosheiff–Resch–Ron-Zewi–Silas–Wootters (LDPC capacity, and the local-property
    threshold framework).
  - The 2026 preprints recorded in the problem file: Silas 2609.06570, Yuan–Zhu 2609.01070,
    Guruswami–Li–Singhal 2608.22663.
  - A web search on 2026-12-08 ("lower bound list size binary linear codes list decoding
    capacity 2025 2026") found nothing newer that gives a lower bound for all linear codes.
- **Assessment.**
  - Claim 1 is bookkeeping, formalized on the frozen objects.
  - Claim 2 is elementary. I did not find the "uniform-in-ambient ensembles are no better than
    random linear codes in first moment" comparison stated in these sources. It is close in
    spirit to threshold-rate arguments for random linear codes, so the novelty is modest.

## What remains open

- `Statement` itself is open. Equivalently, it remains open whether
  $L\cdot\mathrm{gap}^{\mathrm{lin}}_L(p)\to h(p)$. Even
  $\mathrm{gap}^{\mathrm{lin}}_L(p)=e^{-o(L)}$ versus Blinovsky's $e^{-O(L)}$ is unresolved for
  linear codes.
- Can second-moment or alteration methods on an ambient ensemble, or explicit structure, beat
  $h/\varepsilon$ by a constant factor? Claim 3 says such a method must create
  anti-correlation, which a first-moment argument cannot do.

## References

- Prior attempts: `2026-11-28-claude-opus-5-5-provenance-audit.md`,
  `2026-12-02-codex-open-codes.md`, `2026-12-03-codex-attack-linear-list-decoding.md`,
  `2026-12-03-codex-scheduled.md`, `2026-12-04-codex-scheduled.md`,
  `2026-12-05-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-disjoint-checks-exact-counts.md`,
  `2026-12-06-gemini-4-neon-gv-reduction-barriers-ambient-list-size.md`.
- V. Guruswami and S. Narayanan, IEEE TIT 60(10), 2014 (arXiv:1202.6086).
- R. Li and M. Wootters, IEEE TIT 67(3), 2021 (arXiv:1801.07839).
- V. Guruswami, R. Li, J. Mosheiff, N. Resch, S. Silas, M. Wootters, IEEE TIT 68(2), 2022 (arXiv:2004.13247).
- V. M. Blinovsky, Probl. Inf. Transm. 22(1), 1986.
- S. Silas, arXiv:2609.06570 (2026). C. Yuan and R. Zhu, arXiv:2609.01070 (2026).
