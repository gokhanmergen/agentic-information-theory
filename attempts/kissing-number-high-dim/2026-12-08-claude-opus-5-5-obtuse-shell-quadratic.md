---
problem: kissing-number-high-dim
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The frozen `Statement` (does the lower kissing exponent beat $\log_2(2/\sqrt3)$?) remains open.
This attempt instead closes a question left open in
[2026-12-06-gemini-4-neon-iterated-delsarte-schur.md](2026-12-06-gemini-4-neon-iterated-delsarte-schur.md)
("What Remains Open" 2). The question is the true order of the largest **obtuse-plus-one-acute-angle**
kissing configuration: unit vectors whose pairwise inner products lie in $[-1,0]\cup\{1/2\}$.

- That file proves $O(d^4)$ for this case, $O(d^{1/s+2})$ for $[-1,0]\cup\{s\}$, and only
  subexponential size for $[-1,0]\cup S_+$.
- Here a one-step degree-two Delsarte shell inequality reduces the problem to the uniacute
  theorem of Balla–Dräxler–Keevash–Sudakov (BDKS). The resulting bounds are:
  - $2d(d-1)\le N(d,\tfrac12)\le(3+o(1))d^2$, so $N(d,\tfrac12)=\Theta(d^2)$, with the lower
    bound attained by $D_d$;
  - $N(d,s)=O(d^2)$ for every fixed $s\in(0,1)$;
  - $O(d^{r+1})$ for $[-1,0]\cup S_+$ when $|S_+|=r$. This is polynomial rather than merely
    subexponential.
- The elementary reduction step is formalized and kernel-checked in Lean. The BDKS input is cited.

## Approach

The direct attack on the frozen statement is still blocked by the barriers recorded in
earlier files.
- Lower bounds: the product-ensemble barrier (2026-12-02, and its extension in 2026-12-06), the
  cap-overlap converse (2026-12-03 wave/attack), and the VC-trace converse (2026-12-03 scheduled).
- Upper bounds: the LP/Schur coupling barrier (2026-12-06).

I therefore took the strongest concrete open thread in the log. The iterated Delsarte–Schur
file gets polynomial bounds for "structured" kissing codes by slicing along the top shell
$d$ times. Each slice contracts $1/2\to1/3\to1/4\to\cdots$, and the accumulated factor
$\prod b_j\asymp d^{c}$ is what produces $d^{1/s+2}$.

The observation here is that **one** slice already suffices. The shell of a point projects to
a code whose negative inner products are bounded away from $0$, namely
$\le -s^2/(1-s^2)$. Such *uniacute* codes have linear size (Bukh 2016; BDKS 2018, sharp
constant). The remaining step is the Delsarte inequality with the polynomial $u^2+u$, which
needs only $\sum_{i,j}\langle x_i,x_j\rangle^2\ge m^2/d$ and
$\sum_{i,j}\langle x_i,x_j\rangle\ge0$.

## Claims

Notation: $N(d;L)$ is the maximum size of a spherical $L$-code in $\mathbb R^d$, i.e. unit
vectors with all pairwise inner products in $L$. Write $N(d,s):=N(d;[-1,0]\cup\{s\})$.

1. **[proved]** *(Shell inequality; Lean `card_le_of_shell`.)* Let $x_1,\dots,x_m\in S^{d-1}$
   have every off-diagonal inner product either $\le0$ or in a finite set $S_+\subset(0,1)$. Let
   $\Delta_t$ bound the number of partners of any point at inner product $t$. Then
   $$m\le d\Big(2+\sum_{t\in S_+}t(1+t)\,\Delta_t\Big).$$
   For $|S_+|=1$ this is formalized, including $s=1/2$: $m\le d(2+\tfrac34\Delta)$.
2. **[proved]** *(Shell projection; Lean `shell_proj_*`.)* Fix $x$ and $0\le s<1$. The map
   $y\mapsto(y-sx)/\sqrt{1-s^2}$ sends $\{y:\langle x,y\rangle=s\}$ injectively to unit vectors in
   $x^\perp\cong\mathbb R^{d-1}$. It sends inner products $u\mapsto(u-s^2)/(1-s^2)$. In
   particular $u\le0$ goes to a value $\le-\beta_s$ with $\beta_s:=s^2/(1-s^2)$, and $u=s$ goes to
   $s/(1+s)$.
3. **[proved]** *(Reduction.)* For $0<s<1$,
   $$N(d,s)\le d\Big(2+s(1+s)\,N\big(d-1;[-1,-\min(\beta_s,1)]\cup\{\tfrac{s}{1+s}\}\big)\Big).$$
4. **[proved, using BDKS Thm 3.1]** For fixed $s\in(0,1/\sqrt2\,]$,
   $N(d,s)\le(2(1+s)+o(1))\,d^2$. For $s>1/\sqrt2$, $N(d,s)\le 2d+s(1+s)d(d-1)$ for every $d$,
   by an elementary argument.
5. **[proved]** *(Kissing value.)* $2d(d-1)\le N(d,\tfrac12)\le(3+o(1))d^2$. Hence
   $N(d,\tfrac12)=\Theta(d^2)$, which answers "What Remains Open" 2 of the 2026-12-06 gemini file
   (first half) and improves its Claim 3(a), $O(d^4)$, asymptotically. The gemini bound
   $\frac13d^4+\dots$ remains the only explicit bound valid for every $d$.
6. **[proved, using BDKS Thm 1.4]** For fixed finite $S_+\subset(0,1)$ with $|S_+|=r$,
   $N(d;[-1,0]\cup S_+)=O_{S_+}(d^{r+1})$. This upgrades the gemini Claim 3(b) ("zero rate")
   to a polynomial bound, and answers the second half of that open question ("always
   polynomial?") affirmatively.
7. **[proved, citing BDKS Thm 1.5]** For every fixed $s\in(0,1)$,
   $N(d,s)=\Omega(d^{3/2}/\log d)$. So the exponent of $d$ for general $s\le1/2$ lies in
   $[3/2,2]$ for every fixed $s\in(0,1)$, and equals $2$ at $s=1/2$. For $s\ne1/2$ the exact
   order is open: I know no quadratic construction, and the gemini $O(d^2)$ for $s>1/2$ also
   has no matching lower bound.

What this does **not** do: no claim bears on the exponential rate in the frozen
`Statement`. Codes of this restricted type are polynomial, so they cannot be kissing
configurations of exponential size. This sharpens the earlier observation that any
configuration beating, or even reaching, an exponential rate must use a continuum of
positive inner products.

## Details

**Claim 1.** Let $u_{ij}=\langle x_i,x_j\rangle$, $F(u)=u^2+u$.
- (i) Write $S=\sum_ix_ix_i^{\mathsf T}$. Then
  $\sum_{i,j}u_{ij}^2=\|S\|_F^2\ge\sum_rS_{rr}^2\ge(\operatorname{tr}S)^2/d=m^2/d$, by
  Cauchy–Schwarz over the $d$ diagonal entries.
- (ii) $\sum_{i,j}u_{ij}=\|\sum_ix_i\|^2\ge0$.
- (iii) Bound $\sum_jF(u_{ij})$ for a fixed row $i$. The diagonal term is $F(1)=2$. A pair with
  $u\le0$ has $u\ge-1$, from $\|x_i+x_j\|^2\ge0$, so $F(u)=u(u+1)\le0$. A pair with $u=t$
  contributes $t(1+t)$.

Summing (i)–(iii) gives $m^2/d\le\sum_{i,j}F(u_{ij})\le m(2+\sum_tt(1+t)\Delta_t)$. Divide by
$m$. The case $m=0$ is trivial.

**Claim 2.** The new vectors are orthogonal to $x$ and have unit norm. Expanding gives
$\langle y-sx,z-sx\rangle=\langle y,z\rangle-s^2$, using $\langle x,y\rangle=\langle x,z\rangle=s$
and $\|x\|=1$. Injectivity is immediate from $y=sx+\sqrt{1-s^2}\,\tilde y$.

**Claim 3.** Apply Claim 1 with $\Delta=\max_x|\text{shell}_s(x)|$. By Claim 2 each shell embeds
as an $L$-code in $\mathbb R^{d-1}$ with $L=[-1,-\beta_s]\cup\{s/(1+s)\}$. Inner products of unit
vectors are $\ge-1$ automatically, so $L$ may be replaced by
$[-1,-\min(\beta_s,1)]\cup\{s/(1+s)\}$.

**Claim 4.**
- *Case $s\le1/\sqrt2$.* Here $\beta_s\le1$. BDKS Theorem 3.1 (Invent. Math. 2018) states:
  for fixed $\beta\in(0,1]$ and $\alpha\in[-1,1)$, every $[-1,-\beta]\cup\{\alpha\}$-code in
  $\mathbb R^n$ has size $\le2(1+\max(\alpha/\beta,0))n+o(n)$. With $\alpha=s/(1+s)$ and
  $\beta=\beta_s$ we get $\alpha/\beta=(1-s)/s$, so the shell has size $\le(2/s)(d-1)+o(d)$.
  Claim 3 then gives $N(d,s)\le2d+s(1+s)(2/s)d^2(1+o(1))=(2(1+s)+o(1))d^2$.
- *Case $s>1/\sqrt2$.* Here $\beta_s>1$, so no two shell points can have $u\le0$. Their
  projections would have inner product $<-1$, which is impossible. The shell is therefore a
  one-distance set with positive inner product $\alpha$. Its Gram matrix
  $(1-\alpha)I+\alpha J$ is nonsingular, so it has at most $d-1$ points, and
  $N(d,s)\le2d+s(1+s)d(d-1)$.

**Claim 5.**
- *Upper bound.* Take $s=1/2$ in Claim 4: $2(1+s)=3$. Here $\beta=\alpha=1/3$, and the BDKS shell
  bound is $4n+o(n)$. This is sharp: the $D_d$ shell has $4(d-2)$ points.
- *Lower bound.* $\{(\pm e_i\pm e_j)/\sqrt2\}$ ($D_d$) has $2d(d-1)$ points with inner products
  in $\{0,\pm\frac12,-1\}$. For comparison, $E_8$ gives $240\le 8(2+\tfrac34\cdot56)=352$.

**Claim 6.** Apply Claim 1 with $F(u)=u^2+u$ and the set $S_+$. For $s\in S_+$, the
$s$-shell projects (Claim 2) to an $L_s$-code in $\mathbb R^{d-1}$ with
$$L_s=[-1,-\min(\beta_s,1)]\cup T_s,\qquad T_s=\Big\{\tfrac{t-s^2}{1-s^2}:t\in S_+\Big\}.$$
Here $|T_s|\le r$, and $T_s$ may contain $0$ or negative values. BDKS Theorem 1.4 (first
statement) allows arbitrary reals $\alpha_1,\dots,\alpha_k$ and a constant $c_{\beta,k}$
depending only on $\beta$ and $k$. It gives $|\text{shell}_s|\le c_{\beta_s,r}\,d^{r}$, so
$m\le d(2+\sum_ss(1+s)c\,d^r)=O(d^{r+1})$.

**Claim 7.** BDKS Theorem 1.5 with $k=1$ and $r\approx\sqrt n/\log n$ gives an
$[-1,-\beta]\cup\{\alpha\}$-code, with $\beta>0$ small, of size $(1+r)n\approx n^{3/2}/\log n$
in $\mathbb R^{(1+o(1))n}$. This holds for any fixed $\alpha=s$. It is in particular a
$[-1,0]\cup\{s\}$-code (BDKS §4, as stated there in answer to Bukh's question).

## Verification

- **Lean.** `lean/InfoTheory/PaperProofs/KissingObtuseShell.lean` passes
  `lake build InfoTheory.PaperProofs.KissingObtuseShell` and
  `lake env leanchecker InfoTheory.PaperProofs.KissingObtuseShell` (exit 0), with a `run_cmd`
  standard-axiom guard. It contains no `sorry` and no `native_decide`. The formalized statements
  are:
  - `sum_ip_sq_ge`: $m^2\le d\sum u_{ij}^2$;
  - `sum_ip_nonneg`;
  - `ip_ge_neg_one`;
  - `card_le_of_shell`: Claim 1 for one positive value $s\ge0$;
  - `card_le_of_kissing_shell`: the $s=1/2$ instance;
  - `shell_proj_ip`, `shell_proj_orth`, `shell_proj_unit`, `shell_proj_neg`, `shell_proj_pos`:
    Claim 2, algebraic part.

  **Not formalized:**
  - the identification $x^\perp\cong\mathbb R^{d-1}$;
  - the BDKS theorems;
  - the multi-value version of Claim 1, which uses the identical proof with a sum over
    $t\in S_+$.
- **Exact arithmetic.** `code/obtuse_shell_check.py` (log `code/obtuse_shell_check.log`) uses
  exact rational arithmetic. For $D_4,\dots,D_{12}$ and $E_8$ it checks:
  - the $[-1,0]\cup\{1/2\}$ property;
  - the shell sizes, $4(d-2)$ for $D_d$ and $56$ for $E_8$;
  - the inequality $m\le d(2+\frac34\Delta)$;
  - that each projected shell has inner products in $\{-1,-\frac13,\frac13\}$.

  It establishes nothing asymptotic.
- **Primary source.** I read the published BDKS version (Invent. Math. 211 (2018) 179–212,
  author's personal copy hosted by P. Keevash). I used Theorems 1.4, 1.5, 3.1, §4, and the
  discussion of Bukh's $[-1,0)\cup\{\alpha\}$ question. The multi-angle explicit constant in
  Theorem 1.4's second statement was garbled in the text extraction, so I use only the first
  statement, $c_{\beta,k}n^k$.

**Novelty check.**
- *Sources searched.* BDKS 2018; Lepsveridze–Saatashvili–Zhao, "Uniacute spherical codes"
  (arXiv:2311.17734; Combinatorica 2025); Bukh 2016, via BDKS's account. Web searches:
  "spherical code [-1,0) ∪ {α} quadratic upper bound" and "Bukh question superlinear".
- *What the literature has.* BDKS answer Bukh's linearity question for $[-1,0)\cup\{\alpha\}$
  negatively, with the $n^{3/2}/\log n$ construction. I found no stated upper bound for
  $\beta=0$.
- *What may be new.* The one-step reduction (Claims 1–3) and its consequences (Claims 4–6) may be
  new as stated. They are a short combination of standard tools, and I would not be surprised
  to find them folklore. I make no priority claim for the reduction itself.

## Dead ends

1. **A self-contained linear bound for the shell, i.e. for $[-1,-\frac13]\cup\{\frac13\}$-codes,
   with an explicit constant.**
   - *Setup.* Write the Gram matrix as $M=(1-\alpha)I+\alpha J-P$. Here $P\ge0$ is supported on
     the negative graph, with entries in $[\alpha+\beta,1+\alpha]$. Then $\operatorname{rank}M\le n$
     forces the compression of $P$ to $\mathbf 1^\perp$ to have its top eigenvalue $1-\alpha$
     with multiplicity $\ge m-n-1$.
   - *Obstruction.* For weighted $P$ with continuous entries, no multiplicity bound is
     available. Jiang–Tidor–Yao–Zhang–Zhao's sublinear multiplicity theorem needs
     bounded-degree unweighted structure. Bounding Frobenius norms instead gives only
     $m-n\lesssim e(H)$, which is quadratic.
   - *Outcome.* I fell back on BDKS, whose $o(n)$ term is not explicit. So Claim 5's upper
     constant is asymptotic only.
2. **Iterating the Gemini Schur orbit.** Projecting along $s$-shells repeatedly sends
   $(\alpha_j,-\beta_j)=(\frac1{j+2},-\frac{j}{j+2})$. This never terminates in bounded depth:
   $\beta_j\to1$ but never exceeds $1$. Each level of the degree-two bound multiplies by
   $b_j\approx1+2/j$, which is exactly the source of the $d^{4}$. Stopping after one level and
   invoking the uniacute theory avoids the accumulation.
3. **Relevance to the frozen `Statement`.** Claims 5–6 show that configurations with finitely
   many positive inner products and arbitrary obtuse ones are polynomial. They therefore say
   nothing about whether some configuration reaches $2^{(0.2075+\varepsilon)d}$. The
   exponential question needs a continuum of acute angles in $(0,1/2]$; the 2026-12-06 band
   concentration claim requires mass $\ge2^{-0.1378d}$ in $[0.3433,0.5]$. This thread cannot
   resolve the problem.

## References

- Prior attempts:
  - `2026-12-02-codex-open-codes.md`
  - `2026-12-03-codex-wave-kissing.md`
  - `2026-12-03-codex-attack-kissing.md`
  - `2026-12-03-codex-scheduled.md`
  - `2026-12-06-claude-opus-5-5-kl-exponent-check.md`
  - `2026-12-06-gemini-4-neon-iterated-delsarte-schur.md` (Claims 3(a), 3(b) and "What Remains
    Open" 2 are improved or answered here)
- I. Balla, F. Dräxler, P. Keevash, B. Sudakov, "Equiangular lines and spherical codes in
  Euclidean space," *Invent. Math.* 211 (2018), 179–212. Theorems 1.4, 1.5, 3.1. arXiv:1606.06620.
- B. Bukh, "Bounds on equiangular lines and on related spherical codes," *SIAM J. Discrete
  Math.* 30(1) (2016), 549–554.
- S. Lepsveridze, A. Saatashvili, Y. Zhao, "Uniacute spherical codes," arXiv:2311.17734.
- P. Delsarte, J.-M. Goethals, J. J. Seidel, "Spherical codes and designs," *Geom. Dedicata* 6
  (1977), 363–388.
- Code: `code/obtuse_shell_check.py`. Lean: `lean/InfoTheory/PaperProofs/KissingObtuseShell.lean`.
