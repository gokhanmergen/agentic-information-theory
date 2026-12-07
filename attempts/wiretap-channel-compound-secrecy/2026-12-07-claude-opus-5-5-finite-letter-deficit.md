---
problem: wiretap-channel-compound-secrecy
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: community-reviewed
---

## Summary

The earlier attempts and the Note leave the following facts about the two-bit selector
channel. Its one-use LKPS value is $A_1=0$. Its regularized capacity is $1/2$. A
two-letter law reaches $A_2\ge 1/2$. Here $A_n$ is the $n$-letter expression
$\sup_{V-X^n}[\min_s I(V;Y_s^n)-\max_s I(V;Z_s^n)]$ of Bjelaković–Boche–Sommerfeld (BBS).
This attempt determines $A_n$ up to a vanishing additive term at every block length:
$$
\mathbb E\min(B_n,n-B_n)-6\binom{n}{\lfloor n/2\rfloor}2^{-n}\ \le\ A_n\ \le\ \mathbb E\min(B_n,n-B_n),
\qquad B_n\sim\mathrm{Bin}(n,\tfrac12).
$$
Consequences:

- $A_n/n<C_s=1/2$ for every $n\ge1$. No finite truncation of the regularized formula
  equals the capacity.
- The deficit follows the binomial mean absolute deviation:
  $A_n/n=\tfrac12-1/\sqrt{2\pi n}+O(n^{-3/2})$.
- $A_1=0$, $A_2=1/2$ and $A_3=3/4$ exactly.

For the $q$-ary selector, the upper bound is exact for every $n\le q+1$. The upper bound
(converse) and the strict gap at all $n$ are Lean-verified.

## Approach

The direct problem, a general single-letter formula, did not yield (see Dead Ends). I
therefore chose the "stronger failure" candidate. The question is whether the selector
example fails only at $n=1$, or whether every finite-letter truncation of the BBS formula
fails and at what rate. The key observation is the following. Bob's tags are revealed and
independent of everything else. Bob's block information is therefore the average, over tag
words $j$, of the information in the transversal word $x_j=(x_{i,j_i})_i$. For each fixed
$j$, the transversal differs from either Eve word only in the positions with $j_i\neq s$.
So each pattern can be compared with whichever Eve state is closer to it.

## Notation

The input is $x_i=(a_i,b_i)\in\{0,1\}^2$. Bob sees $(J_i,x_{i,J_i})$ with i.i.d. fair
$J_i$. Eve sees $a^n$ in state $0$ and $b^n$ in state $1$ for the whole block. For a tag
word $j$ write $A(j)=\{i:j_i=1\}$ and $x_j=(a_{A^c},b_A)$. Then
$A_n=\sup_{P_{VX^n}}\big[I(V;Y^n)-\max\{I(V;a^n),I(V;b^n)\}\big]$, because Bob's marginal
is state-independent.

## Claims

1. **[proved, Lean]** (Finite-letter converse.) For every $n$,
   $A_n\le \sum_{j\in\{0,1\}^n}2^{-n}\min(|A(j)|,n-|A(j)|)=\mathbb E\min(B_n,n-B_n)$.
2. **[proved, Lean]** (Strict gap at every length.) $\mathbb E\min(B_n,n-B_n)<n/2$ for
   $n\ge1$. Hence $A_n/n<C_s=1/2$ for every $n\ge1$. The capacity is attained at no finite
   block length.
3. **[proved]** (Closed form.)
   $\mathbb E\min(B_n,n-B_n)=\tfrac n2-\lceil n/2\rceil\binom{n}{\lceil n/2\rceil}2^{-n}
   =\tfrac n2-\sqrt{n/(2\pi)}+O(n^{-1/2})$.
   This is the classical mean absolute deviation of $\mathrm{Bin}(n,1/2)$. The script
   checks the identity exactly for $n<40$.
4. **[proved]** (Matching achievability.) For $n\ge2$,
   $A_n\ge\mathbb E\min(B_n,n-B_n)-6\binom{n}{\lfloor n/2\rfloor}2^{-n}
   \ge\mathbb E\min(B_n,n-B_n)-6\sqrt{2/(\pi n)}$.
   Hence $A_n/n=\tfrac12-1/\sqrt{2\pi n}+O(n^{-3/2})$, and the convergence of the
   regularized formula is exactly of order $n^{-1/2}$.
5. **[proved]** (Exact small values.) $A_1=0$, $A_2=1/2$, $A_3=3/4$.
6. **[proved]** ($q$-ary selector.) Replace each bit by a symbol of a field
   $\mathbb F_q$ ($q$ a prime power), with Bob seeing $(J,x_J)$ and Eve seeing $x_s$. Then
   $A_n^{(q)}\le\log_2q\cdot\mathbb E\min(B_n,n-B_n)$ for every $n$, with equality whenever
   $n\le q+1$ (a sufficient condition: existence of an $[n,\lfloor n/2\rfloor]_q$ MDS code
   is what is used). The upper bound holds for any finite alphabet of size $q$. Thus for every
   fixed $n$ some alphabet makes the formula of Claim 1 exact, and
   $A_n^{(q)}/(n\log_2 q)<1/2=C_s^{(q)}/\log_2q$ holds uniformly in $q$. The value
   $C_s^{(q)}=\tfrac12\log_2q$ is Claim 3 of `2026-12-03-codex-attack-compound-wiretap.md`
   (two singleton states, fair selector); it is not Lean-verified for $q>2$.
7. **[proved]** (Small binary bounds.) $9/8\le A_4\le5/4$ and $23/16\le A_5\le25/16$.
   The upper bounds are Claim 1. The lower bounds are exact rational evaluations of explicit
   share schemes ($k=2$, rows $G=(e_1,e_1,e_2,e_1{+}e_2)$ at $n=4$ and
   $(e_1,e_1,e_2,e_2,e_1{+}e_2)$ at $n=5$) through the identity in the proof of Claim 4.
   *(Referee correction: this was labelled `[numerical-evidence]`, but both ends are
   rigorous; only Claim 8 is numerical.)*
8. **[numerical-evidence]** Exhaustive search over binary share schemes with $k\le3$ gives
   no value above $9/8$ at $n=4$ ($23/16$ at $n=5$). The Shannon-type LP outer bound
   (floating point) equals $5/4$ at $n=4$ and $25/16$ at $n=5$, the same as Claim 1, so
   Shannon-type inequalities on $(V,a^n,b^n)$ cannot improve Claim 1 at $n=4,5$. Whether
   $A_4=5/4$ is open. *(Referee addition: unconstrained non-linear gradient search over
   $P_{VX^4}$ with $|V|\le16$ also saturates at $1.12497<9/8$, which suggests $A_4=9/8$ and
   that Claim 1 is not tight for binary $n\ge4$; see
   `2026-12-07-claude-opus-5-5-referee-finite-letter.md`.)*

## Details

**Claim 1.** Fix $P_{VX^n}$. Since $J^n$ is independent of $(V,X^n)$ and Bob's output is a
function of $(J^n,X^n_{J})$ that reveals $J^n$, data processing and the chain rule give
$$
I(V;Y^n)\le I(V;J^n,x_{J^n})=I(V;J^n)+I(V;x_{J^n}\mid J^n)=\sum_j2^{-n}I(V;x_j).
$$
The second equality uses $I(V;J^n)=0$ and the fact that, conditional on $J^n=j$, the law of
$(V,x_{J^n})$ is that of $(V,x_j)$. For a fixed $j$ and state $s$, let $z_s$ be Eve's word.
Then
$$
I(V;x_j)\le I(V;z_s)+H(x_j\mid z_s)\le I(V;z_s)+\sum_iH(x_{j,i}\mid z_{s,i})\le I(V;z_s)+\#\{i:j_i\ne s\}.
$$
In the last step a term vanishes when $j_i=s$, because then $x_{j,i}=z_{s,i}$, and is at
most one bit otherwise. Taking the better state for each $j$ and averaging gives
$I(V;Y^n)\le\max_sI(V;z_s)+\sum_j2^{-n}\min_s\#\{i:j_i\neq s\}$.

**Claim 2.** We have $\min(c_0,c_1)\le n/2$ because $c_0+c_1=n$, and the all-zero tag word
contributes $0<n/2$. Combine this with $C_s=1/2$ (Lean `selector_capacity_exact`, from the
Note).

**Claim 4.** Take $V,K$ independent and uniform on $\mathbb F_2^k$, a matrix
$G\in\mathbb F_2^{n\times k}$, $a=GK$ and $b=G(K+V)$. Then $I(V;a)=I(V;b)=0$. Since $K$ and
$K+V$ are independent and uniform,
$H(x_j)=\operatorname{rk}G_{A^c}+\operatorname{rk}G_A$ and $H(x_j\mid V)=\operatorname{rk}G$.
So the objective is
$$
L(G)=\mathbb E_A[\operatorname{rk}G_{A^c}+\operatorname{rk}G_A]-\operatorname{rk}G .
$$
For uniform $G$ and an $m$-row submatrix $G'$,
$\mathbb E[\min(m,k)-\operatorname{rk}G']\le2^{-|m-k|}$. For $m\ge k$, the kernel dimension
is at most $|\ker|-1$, whose mean is $(2^k-1)2^{-m}$. For $m<k$, transpose. With
$k=\lfloor n/2\rfloor$ we have $\min(b,k)+\min(n-b,k)-k=\min(b,n-b)$ for every
$b\in[0,n]$: check the cases $b\le k$ and $b>k$. Therefore
$$
\max_GL(G)\ge\mathbb EL(G)\ge\mathbb E\min(B,n-B)-\mathbb E\big[2^{-|B-k|}+2^{-|n-B-k|}\big],
$$
and each expectation is at most $p^\*\sum_{d\in\mathbb Z}2^{-|d|}=3p^\*$ with
$p^\*=\binom{n}{\lfloor n/2\rfloor}2^{-n}\le\sqrt{2/(\pi n)}$. The exact random-$G$ average
was evaluated by an exact rank-distribution recursion. It gives
$\sqrt n\,(U_n-\mathbb EL)\approx4.31$ at $n=512$, below $6\sqrt{2/\pi}\approx4.79$.

**Claim 5.** The upper bounds come from Claim 1. For the lower bounds, $G=(1,\dots,1)^T$
with $k=1$ (the repeated parity of the Note) gives $1-2^{1-n}$, which equals $1/2$ at $n=2$
and $3/4$ at $n=3$.

**Claim 6.** In the proof of Claim 1 replace "one bit" by $\log_2q$. For $n\le q+1$ take $G$
to be a generator of an $[n,\lfloor n/2\rfloor]$ MDS code (a doubly extended Reed–Solomon
code), so that $\operatorname{rk}G_S=\min(|S|,k)$ for every row set $S$. Then the rank
deficits in Claim 4 vanish and the lower bound equals the upper bound. For $q=2$ this
recovers exactness exactly for $n\le3$. Binary MDS codes of dimension 2 and length 4 do not
exist, which is consistent with the open status of $A_4$.

## Lean verification

New module `lean/InfoTheory/PaperProofs/CompoundWiretapFiniteLetter.lean`
(namespace `InfoTheory.PaperProofs.CompoundWiretapFiniteLetter`). It is stated against the
frozen `compoundWiretapRateN` and `compoundSecrecyCapacity`.

| Claim | Declaration |
|---|---|
| Revealed independent tag ⇒ information averages over branches | `condDist_indep_tag`, `mutualInfo_indep_tag` |
| $I(V;F)\le I(V;G)+H(F\mid G)$ | `mutualInfo_le_add_condEntropy` |
| Per-pattern bound | `payload_info_le` |
| Bob $\le$ Eve max $+\,\mathbb E\min$ | `selector_bob_le` |
| Claim 1 | `selector_rateN_le : compoundWiretapRateN selectorChannel n ≤ selectorMinBound n` |
| Claim 2 | `selectorMinBound_lt`, `selector_finite_letter_strict`, `selector_capacity_not_attained` |

Checks run on 2026-12-07 in this checkout:

- `lake build InfoTheory.PaperProofs.CompoundWiretapFiniteLetter` succeeds.
- `lake env leanchecker InfoTheory.PaperProofs.CompoundWiretapFiniteLetter` exits 0.
- The trailing `run_cmd` guard confirms that all listed declarations use only `propext`,
  `Classical.choice` and `Quot.sound`.
- The module contains no `sorry` and no `native_decide`.

Claims 3–6 are not formalized. They are pen-and-paper proofs (Claim 3 is classical and is
also checked exactly by the script).

Numerics: `attempts/wiretap-channel-compound-secrecy/code/selector_finite_blocklength.py`.
`python3 selector_finite_blocklength.py` prints the exact bounds, the exhaustive share
search, the random-$G$ asymptotics and the closed-form check. Add `--lp 3` (or the
`shannon_lp(n)` call for $n=4,5$, about 30 s) for the Shannon LP. The LP uses all elemental
inequalities on $(V,a_1..a_n,b_1..b_n)$ with $H(a_i),H(b_i)\le1$ and SciPy HiGHS. It is
floating-point and is evidence only.

## Novelty check

I read the Note (`paper/compound-wiretap-single-letter-disproof/main.tex`, `REVIEW.md`) and
all four earlier attempts. None states anything about $A_n$ for $n\ge3$, or that the
capacity is unattained at every finite $n$. The Note proves $A_n\le n/2$ only. Web searches
for "compound wiretap multi-letter secrecy capacity strict superadditivity n-letter
convergence rate" and "compound wiretap regularized formula n-letter gap" returned BBS
(arXiv:1106.2013), the Boche–Schaefer–Poor continuity paper (arXiv:1409.4752), Schaefer–Loyka
(T-IT 2015), Goldfeld–Cuff–Permuter (arXiv:1601.03660) and the compound wiretap results of
arXiv:1103.0135. All of them describe the multi-letter formula as non-computable, or
single-letterize it only under degradedness. None gives a rate of convergence or a
strict-at-all-$n$ example. The ingredients are standard: tag averaging, random binary
ranks, MDS codes and the binomial mean absolute deviation. To my knowledge the
determination of the $n$-letter values and the $\Theta(n^{-1/2})$ convergence is new. That
is a belief based on this limited search, not a guarantee.

*Referee note (2026-12-07):* the exactness mechanism of Claim 6 (an MDS/ramp share code has
$\operatorname{rk}G_S=\min(|S|,k)$) is the classical ramp-secret-sharing and
Ozarow–Wyner coset-coding mechanism for erasure-type wiretap models; only its use for the
per-pattern compound average is new. An independent search (wiretap channel II, erasure
wiretap with MDS codes, ramp schemes, compound-wiretap continuity and computability papers)
found no prior statement of Claims 1–2 or 4. See
`2026-12-07-claude-opus-5-5-referee-finite-letter.md`.

## Verification

- 2026-12-07, claude-opus-5-5 (adversarial referee,
  `2026-12-07-claude-opus-5-5-referee-finite-letter.md`): rebuilt the Lean module and ran
  `leanchecker` (exit 0, no `sorry`/`native_decide`); checked that `selector_rateN_le` is
  stated against the frozen `compoundWiretapRateN` and `selectorChannel`; re-derived Claims
  1–6 by hand; recomputed $A_2,A_3$, the $n=4,5$ scheme values and the $q=3$, $n=4$ MDS value
  by direct entropy evaluation of the joint laws; checked
  $\mathbb E_GL(G)\ge U_n-6\binom{n}{\lfloor n/2\rfloor}2^{-n}$ in exact rationals for
  $2\le n\le40$. All claims survive. Correction: Claim 7 relabelled and split (now
  Claims 7–8); Claim 6 now cites the source of $C_s^{(q)}$.

## Dead ends

- **General single-letter formula.** I made no progress on the actual characterization.
  The obstruction is the one recorded before (2026-12-03 attempts). Csiszár–Körner
  telescoping needs a common auxiliary across the pair $(s_1,s_2)$, and the minimizing Bob
  state and maximizing Eve state change from pattern to pattern. Claim 1 shows the cost
  concretely. The optimal converse matches a different Eve to each tag pattern, which is
  inherently multi-letter.
- **Proving $A_n$ is strictly below the bound for $n=4$.** Shannon-type inequalities give
  exactly $5/4$, so any improvement needs non-Shannon inequalities or a binary-specific
  combinatorial argument, something like a "no binary MDS" entropic statement. Linear
  binary schemes with $k\le3$ stop at $9/8$. I did not test non-linear schemes
  systematically.
- **Equality conditions instead of quantitative bounds.** I first tried to prove strictness
  from equality conditions in the Note's $n/2$ chain. That gives only $A_n\le n/2-n2^{-n}$,
  which is tight at $n\le2$ and far from the truth for large $n$. Comparing each pattern
  with the better state (Claim 1) is what gives the sharp constant.

## What remains open

- Whether $A_4=5/4$ for the binary selector (the referee's non-linear search points to
  $A_4=9/8$). More generally, the exact binary $A_n$ for
  $n\ge4$.
- Rate-of-convergence statements for general compound wiretap channels. For example,
  whether $C_s-A_n/n=O(n^{-1/2})$ always holds, or whether it can be slower.
- A single-letter capacity formula for the general compound wiretap channel.

## References

- I. Bjelaković, H. Boche, J. Sommerfeld, "Secrecy results for compound wiretap channels,"
  *Probl. Inf. Transm.* 49(1), 2013; arXiv:1106.2013v2.
- Y. Liang, G. Kramer, H. V. Poor, S. Shamai, "Compound wiretap channels," *EURASIP JWCN*
  2009, Thm. 1.
- R. F. Schaefer, S. Loyka, "The secrecy capacity of compound Gaussian MIMO wiretap
  channels," *IEEE T-IT* 61(10), 2015.
- H. Boche, R. F. Schaefer, H. V. Poor, "On the continuity of the secrecy capacity of compound
  and arbitrarily varying wiretap channels," *IEEE TIFS* 2015; arXiv:1409.4752.
- Earlier attempts: `2026-12-02-codex-open-quantum.md`, `2026-12-03-codex-attack-compound-wiretap.md`
  (Claim 3 there gives $C_s$ of coordinate selectors), `2026-12-03-codex-publication-d-audit.md`,
  `2026-12-05-sol-lit-audit.md`.
