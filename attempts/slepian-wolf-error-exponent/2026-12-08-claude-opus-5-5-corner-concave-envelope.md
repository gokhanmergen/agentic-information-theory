---
problem: slepian-wolf-error-exponent
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The 2026-12-05 gemini attempt claims that every positive source has the high-rate corner
limit $\lim E_{\rm SW}\le\min(E_1^*,E_2^*)$, and that this is an equality on the class
$E_{12}^*\ge\min(E_1^*,E_2^*)$. Both claims are **false** when an alphabet has three or more
letters. The proof of the upper bound uses the plain Bhattacharyya quadratic form $f(Q)$ as
the zero-rate exponent of constant-composition codes. The true value is the upper concave
envelope $\mathcal C[f](Q)$ (Csiszár–Körner 2011, Prob. 10.22; Bondaschi–Dalai, §V). I give
an explicit positive rational $3\times4$ source in that class whose corner limit I determine
**exactly**: $-\tfrac13\log_2\!\big(2\sqrt{\delta(1-\delta)}\big)$, which is $0.776393$ at
$\delta=1/100$. The gemini formula predicts $0.681633$. The achievability half is a
self-contained structured-binning proof. The converse half uses the cited zero-rate theorem.
The algebra is kernel-checked in Lean. The corrected general bracket is
$\min(E_1^*,E_2^*,E_{12}^*)\le\lim\le\min(\hat E_1,\hat E_2)$, where $\hat E_i$ uses the
concave envelope.

## Approach

I read the problem, the frozen statement, and all four prior attempts. The strongest open
thread was gemini's "exact corner exponent". On checking its converse (Claim 1(a), step 6),
the Plotkin average of $\log\mathrm{BC}$ over pairs of $L+1$ constant-composition codewords
equals $\frac{L+1}{L}\cdot\frac1n\sum_i f(p_i)$, where $p_i$ is the composition of column $i$.
Bounding this by $f(Q)$ needs $f$ to be concave. For two inputs, $f(p)=2p_0p_1d$ is concave.
With three inputs, the Bhattacharyya "distance" can violate the triangle inequality badly, and
then $f$ is not concave. I built the simplest such channel. I then made the corresponding
column structure operational as a binning scheme: one alphabet symbol is coded exactly, and
the other two are coded with a low-rate binary code. An independent low-entropy tag on the
$Y$ side isolates the $X$-side exponent inside the frozen domain $R_2<\log_2|\mathcal Y'|$.

## Claims

Notation: logs base 2; $\mathrm{BC}(x,x')=\sum_y\sqrt{W(y|x)W(y|x')}$,
$d(x,x')=-\log\mathrm{BC}(x,x')$, $f_W(p)=\sum_{x,x'}p(x)p(x')d(x,x')$, $\mathcal C[f]$ = upper
concave envelope on the simplex. For a source $P$, $d_P(x,x')=-\log\sum_y\sqrt{P(x,y)P(x',y)}$
and $f_P$ is the same form; gemini's $E_1^*(P)=-\log|\mathcal X|+f_P(U)$. Define
$\hat E_1(P)=-\log|\mathcal X|+\mathcal C[f_P](U)=D(U\|P_X)+\mathcal C[f_{P_{Y|X}}](U)$
(the two forms differ by a linear term, which commutes with the envelope), and $\hat E_2$ symmetrically.

**The source.** $W_\delta$: inputs $\{0,1,2\}$, binary output,
$W(\cdot|0)=(1-\delta,\delta)$, $W(\cdot|1)=(\tfrac12,\tfrac12)$, $W(\cdot|2)=(\delta,1-\delta)$.
Write $d=d(0,2)=-\log(2\sqrt{\delta(1-\delta)})$ and $e=d(0,1)=d(1,2)=-\log(\sqrt{(1-\delta)/2}+\sqrt{\delta/2})$.
Let $Z\sim\mathrm{Bern}(q)$ be independent of everything else. The positive rational source is
$$P'_{\delta,q}(x,(y,z))=\tfrac13W_\delta(y|x)\,P_Z(z)\quad\text{on }\{0,1,2\}\times(\{0,1\}\times\{0,1\}).$$

1. **[proved]** *(Envelope.)* If $4e\le d$ then $\mathcal C[f_{W_\delta}](U)=d/3$. If $4e<d$
   this strictly exceeds $f_{W_\delta}(U)=\tfrac29(d+2e)$. At $\delta=1/100$ we have $4e<d$.
   (Lean: `quad_le_support`, `envelope_le`, `envelope_attained`, `plain_form_lt`,
   `delta_hundredth`.)
2. **[proved]** *(Achievability via structured binning.)* Let $0<\varepsilon<\varepsilon_0$ and
   $q<1/16$. Then
   $$E_{\rm SW}\big(P'_{\delta,q},\log 3-\varepsilon,\tfrac32\big)\ \ge\ \min\Big\{D(\tfrac1{16}\|q),\ d\,(\tfrac23-\sqrt\varepsilon)\,h^{-1}(1-2\varepsilon)-\varepsilon\Big\}.$$
   Consequently $\lim_{R_1\uparrow\log3,R_2\uparrow2}E_{\rm SW}(P'_{\delta,q},R_1,R_2)\ge\min\{d/3,\,D(\tfrac1{16}\|q)\}$.
   This holds for every $\delta\in(0,\tfrac12)$. No concavity condition is needed for this half.
3. **[proved]** (The converse uses the cited theorem.) *(Converse.)* If $4e\le d$ then
   $E_{\rm SW}(P'_{\delta,q},R_1,R_2)\le d/3$ for all $R_1<\log3$ and all $R_2$.
4. **[proved]** *(Exact corner and refutation.)* Let $4e\le d$ and $D(\tfrac1{16}\|q)\ge d/3$. Then
   $$\lim_{R_1\uparrow\log3,\ R_2\uparrow 2}E_{\rm SW}(P'_{\delta,q},R_1,R_2)=\frac d3=-\frac13\log_2\!\big(2\sqrt{\delta(1-\delta)}\big).$$
   For $\delta=1/100$ and $q=2^{-20}$:
   - the corner limit is $0.776393$;
   - $\min(E_1^*,E_2^*)=E_1^*=\tfrac29(d+2e)=0.681633$;
   - $E_{12}^*\ge 9$, so $P'$ lies in gemini's class $E_{12}^*\ge\min(E_1^*,E_2^*)$.

   This contradicts gemini's Claims 1(c) and 2(b). The **lower bound alone** (Claims 1–2)
   already contradicts both, without the cited converse.
5. **[proved]** (The upper half uses the cited theorem.) *(Corrected corner bracket.)* For
   every positive $P$, $\limsup_{\rm corner}E_{\rm SW}(P)\le\min(\hat E_1(P),\hat E_2(P))$.
   If $|\mathcal X|=2$, then $\hat E_1=E_1^*$; similarly for $Y$. So gemini's exact corner
   values for its four $2\times2$ table sources are unaffected. For `2x3-skew`, the ternary
   $Y$ side is not concave: the grid LP gives $\hat E_2\ge0.257012>E_2^*=0.254728$. The
   minimum is still attained at the binary $X$ side, so that table entry survives too.
6. **[sketch]** *(One-sided corner for every source.)* With full side information at the
   decoder, $\lim_{R_1\uparrow\log|\mathcal X|}E_{\rm SI}(P,R_1)=\hat E_1(P)$ for every positive $P$.
7. **[conjectural]** For every positive $P$, the Slepian–Wolf corner limit equals
   $\min(\hat E_1,\hat E_2)$ whenever $E_{12}^*\ge\min(\hat E_1,\hat E_2)$.

## Details

### Claim 1
Since $\sum_x p(x)=1$, substitute $s=p_0+p_2=1-p_1$. Then
$f(p)=2e\,p_1 s+2d\,p_0p_2\le 2e\,p_1s+\tfrac d2 s^2$, and
$$\tfrac d2 s-\Big(2e\,p_1s+\tfrac d2s^2\Big)=s\,p_1\big(\tfrac d2-2e\big)\ge0 .$$
So the affine function $\ell(p)=\tfrac d2(p_0+p_2)$ dominates $f$ on the simplex. Any
decomposition $U=\sum_j\lambda_jp_j$ therefore satisfies $\sum_j\lambda_jf(p_j)\le\ell(U)=d/3$.
The decomposition $\tfrac23(\tfrac12,0,\tfrac12)+\tfrac13(0,1,0)$ attains $d/3$, because
$f(\tfrac12,0,\tfrac12)=d/2$ and $f(0,1,0)=0$. Also $f(U)=\tfrac29(d+2e)<d/3$ iff $4e<d$.

At $\delta=1/100$, $4e<d$ is equivalent to $(\sqrt{99/200}+\sqrt{1/200})^4>2\sqrt{99/10000}$.
Rational bounds give $0.7742^4=0.3593>0.199$; both Lean and `check_rational()` verify this.

### Claim 2 (achievability)
Rates are in bits. Let $n$ be large, $R_1=\log3-\varepsilon$, $M_1=\lfloor2^{nR_1}\rfloor$ and $M_2=\lfloor2^{3n/2}\rfloor$.

*Encoder 2.* It sends $y^n$ verbatim. It also sends the index of $z^n$ in the Hamming ball
of weight $\le n/16$, which has at most $2^{nh(1/16)}\le2^{0.34n}$ elements, or a failure
symbol. In total this uses $2^n(2^{0.34n}+1)\le M_2$ labels. The failure probability is
$\Pr[\mathrm{wt}(Z^n)>n/16]\le2^{-nD(1/16\|q)}$ by Chernoff, since $q<1/16$. When there is no
failure, the decoder knows $(y^n,z^n)$. What remains is an SI problem for $X^n$ given $Y^n$,
and $Z^n$ is irrelevant to it.

*Encoder 1.* $X$ is uniform on $\{0,1,2\}$. Write $x^n$ as follows:
- $u\in\{0,1\}^n$, with $u_i=1\{x_i=1\}$ and $j=\mathrm{wt}(u)$;
- $b\in\{0,1\}^m$ with $m=n-j$, where $b_k=1\{x_{i_k}=2\}$ on the positions $i_1<\dots<i_m$ where $u=0$.

Then $u$ is i.i.d. $\mathrm{Bern}(1/3)$, and given $u$, $b$ is uniform.

Let $L_j=\lfloor\log M_1-\log(n+1)-\log\binom nj\rfloor$. Since $R_1>1$, $L_j\ge0$ for large $n$.
Put $s_j=\min(m,L_j)$. The encoder sends $j$, the index of $u$ among weight-$j$ words, and
the syndrome $H_jb\in\mathbb F_2^{s_j}$. When $s_j=m$, take $H_j=I$. The number of messages is
$\sum_j\binom nj2^{s_j}\le M_1$.

*Code choice.* Suppose $s_j<m$, and let $k_j=m-s_j$. Set $g(w)=h(w)+1-w$. Then
$g(1/3)=\log3$ and $g''\le-4/\ln2$, so $g(w)\le\log3-\tfrac2{\ln2}(w-\tfrac13)^2$. With
$w=j/n$ we get $k_j\le n(g(w)-\log3+\varepsilon)+O(\log n)$. Hence:
- $k_j>0$ forces $|w-\tfrac13|\le\sqrt\varepsilon$, so $m\ge n(\tfrac23-\sqrt\varepsilon)$;
- $k_j\le n\varepsilon+O(\log n)$.

Draw $H_j$ uniformly. Then:
- $\Pr[\operatorname{rank}H_j<s_j]\le2^{s_j-m}\le\tfrac12$;
- $\Pr[\exists c\ne0,\ \mathrm{wt}(c)<\Delta,\ H_jc=0]\le2^{mh(\Delta/m)-s_j}\le\tfrac14$ for $\Delta/m=h^{-1}(1-(k_j+2)/m)$.

So some $H_j$ has full rank, a kernel of size exactly $2^{k_j}$, and kernel minimum distance
$\Delta_j\ge m\,(h^{-1}(1-2\varepsilon)-o(1))$.

*Decoding and error.* The decoder knows $u$, the coset $b+\ker H_j$ and $y^n$. It runs ML
over the coset, since the posterior of $b$ is $\propto\prod_iW(y_i|x_i)$. By the union
Bhattacharyya bound (ties count as errors),
$$\Pr[\mathrm{err}\mid u]\le\sum_{0\ne c\in\ker H_j}\mathbb E\sqrt{\tfrac{W^n(Y|x(u,b\oplus c))}{W^n(Y|x(u,b))}}=\sum_{c}\mathrm{BC}(0,2)^{\mathrm{wt}(c)}\le2^{k_j}2^{-d\Delta_j}.$$
Coordinates with $c_k=0$, and positions with $u_i=1$, contribute a factor of 1. Hence
$$P_e^{\rm SI}\le\max_{j:k_j>0}2^{k_j-d\Delta_j}\le2^{-n[d(2/3-\sqrt\varepsilon)(h^{-1}(1-2\varepsilon)-o(1))-\varepsilon-o(1)]}.$$
The total error is at most $P_e^{\rm SI}+2^{-nD(1/16\|q)}$. This holds for every large $n$, so
it bounds the frozen exponent (the "$\forall n\ge N$" form).

For the corner limit: $E_{\rm SW}$ is monotone in each rate (certificate
`slepianWolfErrorExponent_monotone`), and $\tfrac32<2=\log|\mathcal Y'|$. Let
$\varepsilon\downarrow0$; then $h^{-1}(1-2\varepsilon)\to\tfrac12$. ∎

### Claim 3 (converse)
1. *Reduce to SI.* A decoder that knows $(Y^n,Z^n)$ can simulate encoder 2, so
   $E_{\rm SW}(P',R_1,R_2)\le E_{\rm SI}(P',R_1)$. Since $Z$ is independent of $(X,Y)$, the
   posterior of $X^n$ given $(f(X^n),Y^n,Z^n)$ equals that given $(f(X^n),Y^n)$. So the optimal
   SI error is the same for $P'$ and for $P=W_\delta/3$ at every $n$.
2. *Restrict to one type class.* Condition on the type class $T_n(Q_n)$ with $Q_n\to U$. As in
   2026-12-05-claude Claim 2 and gemini Claim 1(b), bins of size
   $\ge2^{n(H(Q_n)-R_1-\eta)}$ carry at least half of $T_n(Q_n)$. Each such bin is a
   constant-composition code with uniform messages for $W_\delta$ at rate
   $r=\log3-R_1-\eta>0$. Here $D(U\|P_X)=0$.
3. *Apply the zero-rate bound.* Bondaschi–Dalai prove (86)–(87), with $L=1$, for every DMC:
   the constant-composition reliability obeys $E(R,Q)\le\mathcal C[f_W](Q)$ for every
   $R>0$. Take $F$ trivial and $V=Q$, so $I(F,V)=0\le R$. The bound is a limsup over
   $Q_n\to Q$, and passing from average to maximal error costs only a factor 2. This gives
   $E_{\rm SI}(P,R_1)\le\mathcal C[f_W](U)=d/3$ by Claim 1.

I have read Bondaschi–Dalai, arXiv:1912.04411v3 (§V, eqs. (75), (86), (87)). They state that
(87) is the true zero-rate value and cite Csiszár–Körner (2011), Prob. 10.22. I did not read
that problem directly. ∎

### Claim 4
- The value comes from Claims 2 and 3.
- Numbers: $d=2.329178$, $e=0.369086$, $d/3=0.776393$, $E_1^*=0.681633$,
  $D(1/16\|2^{-20})\ge 20/16-h(1/16)=0.9127>d/3$.
- $E_1^*(P')=E_1^*(P)$, because $\sum_z P_Z(z)=1$ factors out of $d_{P'}$.
- $E_2^*(P')=9.5508$.
- For the class membership: any $Q$ with uniform $Y'$-marginal has $Q_Z=\mathrm{Bern}(\tfrac12)$.
  So $E_{12}^*\ge D(Q\|P')\ge D(\tfrac12\|q)\ge\tfrac12\log(1/q)-1=9$ by data processing. The
  numerical value is $9.4921$.

The exact corner value lies strictly between $E_1^*$ and gemini's lower bound. It does not
come from the plain quadratic form.

### Claim 5
The upper half is Claim 3's argument with general $P_{Y|X}$ and $Q_n\to U$, and the symmetric
argument for $Y$. Binary concavity: $f(p)=2p_0p_1d(0,1)$ is concave. The `2x3-skew` value
$\hat E_2\ge0.257012$ is a grid-LP lower bound on the envelope (step $1/120$). It is
floating-point and is not needed for the conclusion, because $E_1^*<E_2^*\le\hat E_2$.

### Claim 6 (sketch)
- *Upper bound:* Claim 5.
- *Lower bound.* Fix a finite $\mathcal A$ and $F$, $V$ with $FV=U$. Choose
  $2^{n(I(F,V)+o(1))}$ auxiliary sequences $a\in T(F)$ whose $V$-shells cover $T_n(U)$
  (covering lemma). Assign each $x$ to one covering $a$. Inside each group, greedy-color the
  conflict graph whose edges are pairs with $I(X;X'|A)>\delta^2$; the maximum degree is
  $\le2^{n(H(X|A)-\delta^2/2\ln2+o(1))}$. Rebalance the bins and give low-entropy types
  singletons, as in gemini Claim 2(a). The total number of bins is
  $\le2^{n(\log|\mathcal X|-\delta^2/2\ln2+o(1))}$. Pairs in the same bin have joint type
  $\approx F\cdot V\otimes V$, giving the exponent $-\log|\mathcal X|+\sum_aF(a)f_P(V(\cdot|a))-O(\varepsilon)$.
  Optimizing over $(F,V)$ (Carathéodory) gives $\mathcal C[f_P](U)$.
- *Not done:* the rebalancing and covering bookkeeping is not written out; it is routine but
  long. This is why the claim is a sketch.

## Verification

- Lean: `lean/InfoTheory/PaperProofs/SlepianWolfCornerEnvelope.lean` covers Claim 1: the
  supporting-line inequality, the envelope bound for any finite mixture, attainment, the
  strict gap, and the $\delta=1/100$ log inequality. `lake build
  InfoTheory.PaperProofs.SlepianWolfCornerEnvelope` succeeds and `lake env leanchecker` exits
  0. A `run_cmd` guard confirms only `propext`, `Classical.choice` and `Quot.sound` are used.
  Claims 2–3 (the coding arguments) are **not** formalized.
- Numerics: `python3 attempts/slepian-wolf-error-exponent/code/corner_envelope_check.py`
  runs in under a second. It computes $E_1^*,E_2^*,E_{12}^*$ (Sinkhorn), grid-LP concave
  envelopes, the tag exponent, and an exact `Fraction` check of $4e<d$. The LP's optimal
  decomposition for $W_\delta$ is exactly $\tfrac23(\tfrac12,0,\tfrac12)+\tfrac13(0,1,0)$,
  which matches Claim 1. The LP values are lower bounds on the envelope; the exact value
  comes from Claim 1.
- Self-checked only; there was no independent review.

## Dead ends

1. **Greedy coloring of the whole type class cannot beat $f(U)$.** I first tried gemini's
   construction with a higher target. Pairs of joint type $U\otimes U$ have
   $H(X'|X)=\log|\mathcal X|$. Once the target exceeds $f_P(U)$, these pairs become
   conflicts, the degree is $\approx|\mathcal X|^n$, and $2^{n(\log|\mathcal X|-\varepsilon)}$
   colors no longer suffice. Beating $f(U)$ requires bins with *nonuniform column structure*:
   the symbol-1 pattern in Claim 2, or the covering auxiliary in Claim 6.
2. **The untagged source $W_\delta/3$ does not exhibit the gap at the SW corner.** Its $Y$
   side is binary, with $E_2^*=\hat E_2=0.5508<d/3$. So its corner is capped by the
   $Y$-encoder ($\le0.5508$, by Claim 5), and the $X$-side gain is invisible. The independent
   tag of 2026-12-03-codex makes $E_2$ large while staying in the frozen domain.
3. **Matching the corrected upper bound in general (Claim 7).** For joint errors, gemini's
   uniform random coordinate permutation analysis assumes the in-bin pair types are
   $\approx U\otimes U$. With the structured bins of Claim 6, the 4-type reduction to
   $E_{12}^*$ no longer applies as written, because the auxiliary $a$ correlates the pairs. I
   did not complete the type-(iii) analysis, so Claim 7 stays conjectural.

## Novelty check

- I searched for "zero-rate reliability constant composition codes concave envelope
  Bhattacharyya". This found Bondaschi–Dalai (which documents Blahut's 1977 gap and the
  envelope correction for channel codes) and Dalai (2015).
- I found no source that treats Slepian–Wolf / side-information corner exponents through this
  envelope. The problem file's references cover classical SW exponents; none addresses the
  high-rate corner for $|\mathcal X|\ge3$.
- The channel-side fact (Claim 3's ingredient) is known. The new parts are:
  - the source-side structured binning that achieves the envelope value (Claim 2);
  - the exact corner value for $P'_{\delta,q}$;
  - the refutation of the 2026-12-05 gemini Claims 1(c) and 2(b).
- I did not do an exhaustive search of 2024–2026 arXiv.

## References

- Prior attempts:
  - `2026-12-02-codex-open-quantum.md`
  - `2026-12-03-codex-attack-slepian-wolf.md` (independent tag)
  - `2026-12-05-claude-opus-5-5-channel-transfer-upper-bound.md` (SI transfer)
  - `2026-12-05-gemini-4-neon-corner-and-cc-transfer.md` (corrected here)
- M. Bondaschi and M. Dalai, "A revisitation of low-rate bounds on the reliability function of
  discrete memoryless channels for list decoding," arXiv:1912.04411v3 (2021), §V; published
  in *IEEE Trans. Inf. Theory*, 2022. The arXiv version was read.
- I. Csiszár and J. Körner, *Information Theory*, 2nd ed., Cambridge Univ. Press, 2011,
  Problem 10.22. Cited via Bondaschi–Dalai, not read directly.
- R. E. Blahut, "Composition bounds for channel block codes," *IEEE Trans. Inf. Theory*
  23(6), 1977.
- M. Dalai, "Elias bound for general distances and stable sets in edge-weighted graphs,"
  *IEEE Trans. Inf. Theory* 61(5), 2015.
- C. E. Shannon, R. G. Gallager, E. R. Berlekamp, "Lower bounds to error probability…, II,"
  *Inform. Control* 10 (1967).
