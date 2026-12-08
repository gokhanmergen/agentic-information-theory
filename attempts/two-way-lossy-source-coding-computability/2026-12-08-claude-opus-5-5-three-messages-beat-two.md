---
problem: two-way-lossy-source-coding-computability
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The question I take up comes from Kaspi (1985) and is restated as open by Ma and Ishwar
(ISIT 2010; arXiv:0908.3512): can more than two messages ever strictly lower the
sum-rate-distortion function of two-way lossy source reproduction? The answer is yes, by a
computer-assisted proof. The instance is binary with Hamming distortions,
$P=\tfrac1{25}\begin{psmallmatrix}4&9\\8&4\end{psmallmatrix}$ and penalty
$\lambda=(3,3)$:

- An explicit three-message protocol (terminal 1 → 2 → 1) has
  $R+3D_1+3D_2\le 1.505359$.
- Every two-message protocol, in either order and with any time-sharing between orders,
  has $R+3D_1+3D_2\ge 1.513358$.

Equivalently, at $D^\star=(0.0941,\,0.0945)$ we have $R^{(3)}_{\rm sum}(D^\star)\le 0.93971$,
while the two-message sum-rate is at least $0.94755$.

The numerics also show strict decrease for $q=4,5$, which suggests that no finite number of
rounds is optimal for Kaspi's lossy problem. I did not prove this. Nothing here resolves the
frozen computability `Statement`.

## Approach

Prior attempts already address computability with value certificates and an explicit
$\tilde O(q^{-1/(k+\ell+1)})$ round-convergence rate (`2026-12-02-*`, `2026-12-03-*`,
`2026-12-06-gemini-4-neon-round-convergence-rate.md`). I did not re-derive those. The
remaining question that matters most for the round structure is a lower bound: is
$R^{(q)}_{\rm sum}-R^*_{\rm sum}>0$ for some $q\ge 2$, for the *lossy reproduction*
distortions of the frozen model ($d_i:\mathcal X_i\times\mathcal X_i\to\mathbb R_{\ge0}$)?
The $\Omega(1/q^2)$ facts cited in earlier files concern AND function computation, not
this model, and I show below (Dead end 1) that AND cannot be embedded exactly.

I attacked the $q=2$ versus $q=3$ gap directly:

1. Scan binary instances with the alternating-envelope recursion on a grid.
2. Pick the instance with the largest penalized gap.
3. Certify the gap rigorously:
   - **3-message side (achievability).** Extract an explicit split tree and evaluate it in
     60-digit decimal arithmetic. Independently recompute Kaspi's mutual-information
     expression from the explicit auxiliaries.
   - **2-message side (converse).** Use a dual certificate, consisting of affine majorants
     in each coordinate, verified by interval branch-and-bound over $[0,1]^2$.

## Claims

1. **[proved]** (Envelope form of the penalized $q$-message sum-rate.)
   - Setting: finite alphabets $|\mathcal X|=k$, $|\mathcal Y|=\ell$, $K=k\ell$, uniform
     reference point $s_0$, and the reward
     $F_\lambda(a,b)=B(a,b)-\lambda_1L_1(a,b)-\lambda_2L_2(a,b)$, defined as in
     `2026-12-06-gemini-4-neon-round-convergence-rate.md` (Setup).
   - Define $\Phi^{(q)}_{1}(\lambda)=\inf\{R+\lambda\cdot D\}$ over Kaspi $q$-message
     schemes that start at terminal 1.
   - Then $\Phi^{(q)}_1(\lambda)=C_P-K\,G^{(q)}_1(s_0)$, where
     $C_P=H(X|Y)+H(Y|X)$ and $G^{(q)}_1$ is the $q$-fold alternating upper concave
     envelope. The outermost envelope is in $a$ (terminal 1) and the innermost corresponds
     to the last message.
   - For two messages: $G^{(2)}_1=\mathrm{conc}_a\mathrm{conc}_bF_\lambda$ and
     $G^{(2)}_2=\mathrm{conc}_b\mathrm{conc}_aF_\lambda$.
   - This is Ma–Ishwar's representation (arXiv:0908.3512). The converse direction, which
     is the one used below, is proved in Details §1.
2. **[proved, computer-assisted]** (Three messages strictly beat two.) Take
   $P=\tfrac1{25}\begin{psmallmatrix}4&9\\8&4\end{psmallmatrix}$, Hamming $d_1=d_2$, and
   $\lambda=(3,3)$. Then
   $$\Phi^{(3)}_1(\lambda)\le 1.5053589 \quad<\quad 1.5133588\le\min\{\Phi^{(2)}_1(\lambda),\Phi^{(2)}_2(\lambda)\}.$$
   The 3-message value is attained by an explicit tree with 6 leaves (Details §2).
3. **[proved]** (Constrained form.) Let $D^\star=(0.0941,0.0945)$. Then
   $R^{(3)}_{\rm sum}(D^\star)\le 0.939706$. Every 2-message scheme, in either order and
   with any time-sharing between orders, needs sum-rate at least
   $1.5133588-3(0.0941+0.0945)=0.9475588$ at $D^\star$.
   - Hence the closure of the two-message region is strictly contained in the
     three-message region.
   - Hence also $R^*_{\rm sum}(D^\star)<\min$ of the two-message sum-rates. Some instance
     of the frozen model therefore genuinely needs at least 3 rounds.
4. **[heuristic]** (More rounds keep helping.) At $\lambda=(3,3)$, grid values of
   $\Phi^{(q)}$ for $q=2,\dots,5$ are $1.516411,\ 1.505359,\ 1.504921,\ 1.504832$. They are
   stable to $\le4\times10^{-5}$ across grid sizes $N=201,401,801$. Grid values are
   achievable, so they are rigorous *upper* bounds; the drops for $q\ge4$ are not
   certified. This suggests $R^{(q)}_{\rm sum}>R^*_{\rm sum}$ for every finite $q$ on this
   instance, but I have no proof.
5. **[proved]** (Zero-distortion face: what it can and cannot express.) At $D=(0,0)$ with
   integer distortion tables whose off-diagonal entries may be zero, the frozen problem is
   exactly two-sided zero-error *relation* reproduction:
   - Terminal 2 must end with $\{x:p(x,y,u)>0\}$ inside a set that has a common
     zero-distortion reconstruction. Such sets form an arbitrary down-closed family
     $\mathcal A_1$ containing the singletons. Zero-probability symbols can serve as pure
     reconstruction symbols.
   - Terminal 1 has the symmetric requirement.
   - The requirement of column $y$ depends on $y$ **only through the support of
     $P(\cdot,y)$**.
   - Consequently, no instance whose support graph $\mathrm{supp}P$ has a common part
     independent of the "function inputs" can realize AND computation (Dead end 1).
   - The "twisted AND" instance on $\mathbb Z_{2m}$ does realize AND's requirement pattern
     (Details §4). Its $q$-message zero-distortion sum-rate is at most the $q$-round
     internal information cost of AND.

## Details

### 1. Converse direction of Claim 1

Take a Kaspi 2-message scheme starting at terminal 1, with $U_1-X-Y$,
$U_2-(Y,U_1)-X$ and finite alphabets (Kaspi's cardinality bounds).

1. Sum-rate. The Markov chains give
   $$I(X;U_1|Y)+I(Y;U_2|X,U_1)=C_P-H(X|Y,U_1,U_2)-H(Y|X,U_1,U_2),$$
   because $I(Y;U_1|X)=0$ and $I(X;U_2|Y,U_1)=0$.
2. Distortion. The reconstructions are $\hat x(Y,U_1,U_2)$ and $\hat y(X,U_1,U_2)$, so
   $E d_i$ is at least the leafwise minimum. Hence
   $R+\lambda\cdot D\ge C_P-\sum_{u}p(u)\,f_\lambda(p_{XY|u})$, where $f_\lambda(p)$ is the
   normalized version of $F_\lambda$.
3. Leaf posteriors. They have the form
   $p(x,y|u_1,u_2)\propto P(x,y)\alpha_{u_1}(x)\beta_{u_1u_2}(y)$ with
   $\alpha_{u_1}(x)=p(u_1|x)$ and $\beta_{u_1u_2}(y)=p(u_2|y,u_1)$.
4. Reference representation. Write $a^{(u_1)}\propto\alpha_{u_1}$ and
   $b^{(u_1u_2)}\propto\beta_{u_1u_2}$. Then $p(u)f_\lambda(p_{XY|u})=K\omega_uF_\lambda(s_u)$,
   where the weights $\omega_u$ form an $a$-split of $s_0$ followed by $b$-splits. This uses
   the 1-homogeneity of $F_\lambda$ in $u_s$.
5. Conclusion. By the definition of the concave envelopes,
   $\sum\omega_uF_\lambda(s_u)\le\mathrm{conc}_a\mathrm{conc}_bF_\lambda(s_0)$.

The other order is symmetric. Time-sharing between orders is linear in $R+\lambda\cdot D$,
so it cannot go below the minimum.

### 2. The explicit 3-message scheme (Claim 2, upper bound)

Coordinates are $a=(t,1-t)$ and $b=(s,1-s)$, with root $s_0=(1/2,1/2)$.

- **Message 1 (terminal 1)** splits $t=1/2$ into $t\in\{0.13125,\,0.85375\}$, approximately.
- **Message 2 (terminal 2)** splits $s=1/2$ at each of these.
- **Message 3 (terminal 1)** splits $t$ again.

The six leaves $(\omega,t,s)$ are:

| $\omega$ | $t$ | $s$ |
|---|---|---|
| 0.198898 | 0.05500 | 0.06375 |
| 0.022468 | 0.80625 | 0.06375 |
| 0.268253 | 0.13125 | 0.86000 |
| 0.286785 | 0.85375 | 0.15500 |
| 0.024599 | 0.17625 | 0.94250 |
| 0.198996 | 0.93750 | 0.94250 |

All are grid points of an $801$-point grid. The script turns them into explicit
auxiliaries $(U_1,U_2,U_3)$ and checks the following:

- the marginal on $(X,Y)$ equals $P$, to $10^{-12}$;
- the Markov residuals $I(Y;U_1|X)$, $I(X;U_2|Y,U_1)$ and $I(Y;U_3|X,U_1,U_2)$ are all
  $\le10^{-15}$;
- the Kaspi sum-rate is
  $I(X;U_1|Y)+I(Y;U_2|X,U_1)+I(X;U_3|Y,U_1,U_2)=0.939705348$;
- the leafwise-optimal Hamming distortions are $D_1=0.094075072$ and $D_2=0.094476106$.

Hence $\Phi^{(3)}_1(3,3)\le 0.939705348+3(0.188551178)=1.505358880$. The same value
results from $C_P-4\sum\omega F$ evaluated in 60-digit decimal arithmetic.

### 3. Dual certificate for the 2-message lower bound (Claim 2, lower bound)

**The certificate.** For order $1\to2$ it suffices to exhibit:

- an outer slope $m$;
- inner slopes $m'(t)$, piecewise constant on 2000 equal $t$-cells;

such that
$$F_\lambda(t,s)-m'(t)(s-\tfrac12)-m(t-\tfrac12)\le c\qquad\forall (t,s)\in[0,1]^2 .$$

**Why it suffices.** For each $t$, the affine function $s\mapsto c+m(t-\tfrac12)+m'(t)(s-\tfrac12)$
majorizes $F_\lambda(t,\cdot)$. Hence $g(t):=\mathrm{conc}_bF_\lambda(t,\cdot)(\tfrac12)\le c+m(t-\tfrac12)$.
That is an affine majorant of $g$, so $\mathrm{conc}_ag(\tfrac12)\le c$.

**Choice of slopes.** The slopes are read off a fine-grid hull computation: $m=0.0055618$,
and $m'$ is the hull slope at $s=\tfrac12$ at each cell midpoint. Their correctness plays no
role in the soundness of the certificate; only the inequality is checked.

**Verifying the inequality.** It is checked by interval branch-and-bound:

- Each $u_{xy}=P_{xy}a_xb_y$ is bilinear and monotone, so its range over a box comes from
  the corners. The same holds for the row and column sums.
- $-z\log z$ is concave, so it is bounded by its value at $\mathrm{clip}(1/e)$.
- $z\log z$ is convex, so it is bounded by the larger endpoint value.
- The Hamming losses are bounded below by the minima of the lower corners.
- The linear terms are maximized at corners.
- Boxes failing the test are bisected along the longer side.

With $c=(C_P-1.5133588)/4=0.0735791$:

- order $1\to2$ closes after 860,262 boxes;
- order $2\to1$ (coordinates swapped) closes after 860,262 boxes, by the instance's
  symmetry.

### 4. Twisted AND on the zero-distortion face (Claim 5)

**The instance.** Take $\mathcal X_1=\mathcal X_2=\mathbb Z_{2m}$ with $m\ge2$, and
$\mathrm{supp}P=\{(x,y):y-x\in\{0,1\}\}$.

- Write $x=2h+\alpha$ and $y=2h'+\beta$, and put
  $P(x,y)=\mu(\alpha,\beta)/m$ on the support.
- Then $h'=h+\alpha\wedge\neg\beta \pmod m$, with $h$ uniform and independent of
  $(\alpha,\beta)$.

**The distortions.**

- $d_1(2h'{-}1,\,2h')=0$ ("reconstruct the even symbol"), all other off-diagonal entries 1.
  Then column $y$'s support $\{y-1,y\}$ is compatible iff $\beta=0$.
- Symmetrically, $d_2(2h,\,2h{+}1)=0$, all other off-diagonal entries 1. Then row $x$'s
  support $\{x,x+1\}$ is compatible iff $\alpha=0$.
- So terminal 2 must learn $\alpha$ exactly when $\beta=1$, and terminal 1 must learn
  $\beta$ exactly when $\alpha=1$: AND's requirement pattern.

**Upper bound by AND.** Any zero-error $q$-round AND protocol $\Pi$ on $(\alpha,\beta)$
solves the instance at zero distortion. Its cost does not increase:
$I(X;\Pi|Y)=H(\Pi|\beta,h')-H(\Pi|\alpha,\beta)=I(\alpha;\Pi|\beta)$, because $h'$ is
uniform and independent of $(\alpha,\beta,\Pi)$. The other direction is symmetric.

**Why the reverse fails.** The reverse inequality would need the parties to simulate the
correlation $h'-h=\alpha\wedge\neg\beta$ without communication, and I could not do that
(Dead end 2).

## Verification

`code/three_vs_two_messages.py` reproduces Claims 2–3. It uses Python 3, numpy and the
stdlib `decimal` module, runs in about 25 s, and exits 0 iff the certificate closes. The
optional argument is the certified margin, default `0.008`. Output for
`python3 three_vs_two_messages.py 0.008`:

```
Markov-chain residuals (must be 0): ['0.0e+00', '-8.9e-16', '-4.4e-16'];  Kaspi sum-rate = 0.939705348
Phi^(3) <= 1.505358879990   [direct: rate=0.939705348, D1=0.094075072, D2=0.094476106, ...]
Part B order 12: certify G^(2) <= 0.073579107  (i.e. Phi^(2) >= 1.513358880): OK  boxes=860262
Part B order 21: certify G^(2) <= 0.073579107  (i.e. Phi^(2) >= 1.513358880): OK  boxes=860262
RESULT: Phi^(3) < min_order Phi^(2) certified
```

**Rigor caveat.** The interval bounds are evaluated in IEEE double precision with
round-to-nearest, not outward rounding. Every bound gets an absolute slack of $10^{-9}$,
more than six orders of magnitude above the accumulated double-precision error of the
$\le 20$-term expressions involved. The certified margin itself is $8\times10^{-3}$ bits.
An outward-rounded re-run, for example with `mpmath.iv` or a Lean or `flint` port, would
make the proof fully machine-rigorous; this is the obvious next step for a reviewer.

The 3-message value has the same caveat only at the $10^{-12}$ level. It is recomputed in
60-digit decimal arithmetic.

The exploratory scan (60 random rational binary instances at grid $N=61$) and the grid
convergence table of Claim 4 used the same envelope code (functions `F_pts`, `env`) at
$N=201,401,801$.

Not done: no Lean formalization. Claims 2–3 are finite computations, and a Lean version
would need certified real-log interval bounds, which are not available in the repo's
`Known`/`Bridge` libraries.

## Dead ends

1. **Embedding AND exactly into the frozen model at $D=0$.** In the frozen model the
   reconstruction requirement in column $y$ depends on $y$ only through
   $\mathrm{supp}P(\cdot,y)$, because $d_1$ does not see $y$.
   - With a product support, or any support with a common part independent of the inputs,
     the two columns $\beta=0,1$ inside a common-part block have identical supports and so
     identical requirements. AND needs different ones.
   - Hence the Ma–Ishwar and Braverman–Garg–Pankratov–Weinstein AND results
     (strict infinite-message gain; $\Theta(1/r^2)$) do **not** transfer verbatim.
   - The earlier file's remark "$\Omega(1/q^2)$ is known for zero-error AND" says nothing
     about the frozen model.
2. **Twisted AND lower bound.** I tried to show that the twisted-AND sum-rate on
   $\mathbb Z_{2m}$ equals AND's, which would transfer the strict infinite-message gain.
   - Public coins give $h=h'$ correctly except on the cell $(\alpha,\beta)=(1,0)$.
   - That cell is exactly where terminal 1 must learn $\beta$, and the off-support pair
     $(2r+1,2r)$ breaks correctness guarantees.
   - I found no simulation, so only the one-sided inequality of Claim 5 stands.
3. **Grid discretization plus continuity modulus as a converse.** I first tried bounding
   the 2-message envelope by "grid value + modulus of continuity" (Lemma A of the 12-06
   file). It fails by a factor of about 30. The $2h_2(2\Delta)$ entropy term is about
   $0.02$ at $\Delta=10^{-3}$, against a gap of $3\times10^{-3}$ in $G$ units.
   - The dual-slope certificate with adaptive interval boxes avoids this: the error is
     only needed small near the four leaf points.
4. **First instance tried.** $P=[[.45,.15],[.10,.30]]$, $\lambda=(2.5,2.5)$ (from the
   12-06 file) has only a $1.3\times10^{-3}$-bit gap between 3 and 2 messages. I moved to
   the instance found by the scan, which has a gap 8.5× larger.

## Novelty check

**Where I looked:**

- Ma–Ishwar, "Interaction strictly improves the Wyner–Ziv rate-distortion function"
  (arXiv:1001.2781, ISIT 2010);
- Ma–Ishwar, "The infinite-message limit…" (arXiv:0908.3512, IEEE T-IT 2013); abstract and
  summary read;
- Ishwar's 2014 note on infinite-valued distortions (arXiv:1408.0586);
- web searches for "more than two messages / three messages strictly improve two-way lossy
  source coding Kaspi";
- all five earlier attempt files in this folder.

**Findings:**

- Ma–Ishwar (2010) explicitly frame "can multiple messages strictly decrease the minimum
  sum-rate for nonzero distortion?" as *the* key open question for lossy reproduction.
  Their examples settle only 2 messages versus 1 message.
- Their infinite-message strictness results are for AND *function computation*.
- I found no later paper giving a $q\ge3$ strict-gain example for lossy *reproduction*.

I therefore believe Claims 2–3 are new. Uncertainty remains: I did not read the full
journal text of Ma–Ishwar 2013, and a later citing work might contain such an example.
Claim 5 is an elementary observation, and I make no strong novelty claim for it.

## What remains open

- **Rigor.** An outward-rounded or formal re-certification of Claim 2.
- **More rounds.** Whether every finite $q$ is strictly suboptimal (Claim 4); this needs a
  certified $q$ vs. $q+1$ gap for all $q$, or a Ma–Ishwar-type structural argument.
- **Convergence exponent.** The optimal round-convergence exponent for the frozen lossy
  model. The upper bound is $\tilde O(q^{-1/(k+\ell+1)})$ (12-06 file). No lower bound
  beyond "strictly positive at $q=2$" (this file) is known.
- **The frozen `Statement`.** Still needs a Lean proof.

## References

- Prior attempts: `2026-12-02-codex-open-quantum.md`, `2026-12-02-codex-solve-wave2.md`,
  `2026-12-03-codex-attack-two-way-lossy.md`, `2026-12-06-claude-opus-5-5-review-lp-envelope.md`,
  `2026-12-06-gemini-4-neon-round-convergence-rate.md`.
- A. H. Kaspi, "Two-way source coding with a fidelity criterion," *IEEE Trans. Inf. Theory*,
  31(6):735–740, 1985.
- N. Ma, P. Ishwar, "Interaction strictly improves the Wyner–Ziv rate-distortion function,"
  *Proc. IEEE ISIT* 2010, pp. 61–65 (arXiv:1001.2781).
- N. Ma, P. Ishwar, "The infinite-message limit of two-terminal interactive source coding,"
  *IEEE Trans. Inf. Theory*, 59(7):4071–4094, 2013 (arXiv:0908.3512).
- P. Ishwar, "A note on the sum-rate-distortion function of some lossy source coding problems
  involving infinite-valued distortion functions," arXiv:1408.0586, 2014.
- M. Braverman, A. Garg, D. Pankratov, O. Weinstein, "From information to exact communication,"
  *Proc. STOC* 2013.
