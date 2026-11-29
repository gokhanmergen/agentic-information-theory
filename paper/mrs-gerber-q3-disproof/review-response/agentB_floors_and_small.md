# Agent B — Floors active + smaller §6 issues: investigation report

Investigator: floors-and-details (Agent B). Sources read in full:
`paper/mrs-gerber-q3-disproof.tex` (§3, §4.1, §6.1–§6.3, §6.6, Appendices
D–F), `results/cycle1/checkpoint1_ASD-STE100.md` (B1),
`results/cycle2/checkpoint2_ASD-STE100.md` (C2-A),
`results/cycle3/checkpoint3_ASD-STE100.md` (C3-A/B/C),
`results/cycle3/branchB_zeta.md` (C3-B),
`results/cycle4/checkpoint4_ASD-STE100.md` (C4-A/B/C),
`results/cycle4/branchC_joint_hunt.md` (C4-C).
All numerical assertions below were recomputed with plain Python
(`math`, float64); scripts kept at `/tmp/floors_check2.py`,
`/tmp/boundary_diag.py`. No Lean builds. No `.tex` file was edited.

Claims are labelled [proved]/[sketch]/[heuristic]/[conjectural] per
repo house rules.

## 0. Verdicts

| # | Reviewer concern | Verdict |
|---|---|---|
| 1 | Entropy floors never proved active | **VALID — genuine gap, load-bearing.** The paper asserts it in §3 and uses it in Theorem 2 (joint form), but no source proves it. Cycle 1 explicitly labels it [conjectural]. The C4-C "proof" (monotonicity of $f_q$) is invalid as stated; the Cycle 2 KKT-multiplier remark does not prove it either. A proof exists (Lemma 1 below) — it was never written down. |
| 2 | §6.2 Proof 2 notation ($a_j, b_j, F, \ell_j, \rho_j, y, \zeta$, …) | **VALID, and worse than stated.** $\zeta$ is not in Proof 2 at all (it is in Appendix D, also undefined there, with $w, k, t, \varepsilon, H, A, \tilde M, L, Q, N_2, P_2, E$). Proof 2 uses $a_j, b_j, F(a), \ell_j, \rho_j, y$ without definitions, and has **two notation collisions**: $F$ is both the objective $F(\theta)$ and the auxiliary $F(a)=\ln(1+2ra)$; $\rho$ is both the convolution radius $\rho=s_0r$ and the ratio function $\rho(a)$. The dummy $u$ in $\rho'(u)$ collides with the entropy $u$. |
| 3 | §6.3 boundary uses $\mu$ on an edge where $\mu=0$ | **VALID in substance, mislocated.** On the edge $\theta_Q=\pi/3$ the paper's comparison ($\mu(R,\Phi)>0$ vs $\mu_P<0$) is correct. The error is on the **other** edge, $\theta_P=\pi/3$, where the paper writes "against $\mu_P<0$" — but $\mu_P=0$ there exactly ($\sin 3\theta_P=0$). The comparison must use $\mu_Q<0$. The underlying sign argument is sound once the right $\mu$ is named. |
| 4 | §4.1 "symmetric" uses reflection $j\mapsto -j$, but the branch has a different axis | **VALID.** §4.1 defines symmetric as $P_t=(1-2t,t,t)$ (invariant under $j\mapsto -j$), but §6.1 calls the $\theta=\pi/3$ distributions "symmetric ( $P_t$ of §4)" — they are not $P_t$; they are rotations $(t,t,1-2t)$, invariant under $j\mapsto 1-j$, not $j\mapsto -j$. Fix by defining "symmetric" as "two entries equal" (= invariant under *some* reflection) with peaked/dipped cases distinguished. |
| 5 | Diagonal (D) "follows as a corollary of the global minimum" | **VALID — the corollary claim is false.** Global minimality at $(0,0)$ gives $D(\theta)>D(0)$, not $D'(\theta)>0$. (D) is **not load-bearing**: it is referenced nowhere except its definition and the false corollary claim; the assembly does not use it. Also the proved half is $D'>0$ on $(\pi/6,\pi/3)$, not $(\pi/6,\pi/3]$ — $D'(\pi/3)=0$. Fix by rewording (D) as an unproved numerical observation and deleting the corollary claim. |

---

## 1. Floors active — the gap is real, and here is the proof

### 1.1 What the sources actually say (quotes)

Cycle 1, B1 (checkpoint1, §2, "Boundary minimisers"):

> "The active-floor claim (an attaining pair can always be chosen with
> $H(P^*)=u$, $H(Q^*)=v$) is **[conjectural]**, not claimed."

Cycle 1, dead ends (§7):

> "'attaining pair can be chosen with $H(P^*)=u$' (unproved —
> [conjectural], not assumed anywhere in the kept work)."

Cycle 4, §2.1 (Link 0) nevertheless asserts:

> "(Cycle 1 B1, C2-A §4.2, C4-C §2.) $f_3(u,v)$ is attained (finite $q$,
> compactness + continuity of $H$), **the entropy floors are active at
> the optimum**, and the Fourier parametrisation reduces the joint
> problem exactly to $\min J(\theta_P,\theta_Q)$ …"

That citation chain does not support the claim [proved]:

- **Cycle 1 B1** says the opposite (quoted above: [conjectural]).
- **C2-A §4.2** refers to branch A §4.2 of Cycle 2 (the fixed-Q
  level-curve section, labelled [heuristic] in the branch file) — it
  discusses the level curve and Claim 7 ($F$ increasing along it),
  not the floors-active claim. The related fact that the level curve
  reaches every $\theta$ for $u>1$ (because
  $h(r_{\max}(\theta),\theta)\le1<u$) **is** proved, in branchA
  §4.3 ("Reachability [proved]") — that is Step 2 of Lemma 1 below,
  and the only part of the floors argument that exists anywhere in
  the sources. But reachability alone does not give floors-active:
  it does not show the global minimiser can be moved onto the level
  curves. The moving step (Step 3 of Lemma 1) appears nowhere in the
  sources.
- **C4-C §2** (branchC_joint_hunt.md, §2) argues:

  > "the entropy constraints are active at the optimum: $f_q$ is
  > nondecreasing in each argument (a larger entropy floor shrinks the
  > feasible set), so the infimum over $\{H\ge u\}$ is attained on
  > $\{H=u\}$."

  This inference is **invalid as stated** [proved]: monotonicity of the
  *value function* $f_q$ in the floor does not imply the *minimiser*
  lies on the equality surface. What monotonicity gives is: if
  $(\hat P,\hat Q)$ minimises at floor $u$ with $H(\hat P)=u'>u$,
  then $f_q(u',v)=f_q(u,v)$ — the value at the larger floor equals
  the value at $u$. It does not produce a minimiser with $H(P)=u$.
  (The statement happens to be true, by Lemma 1 below, but C4-C's
  argument is not a proof of it.)

- **Cycle 2** (checkpoint2, §2, "Symmetric point is a KKT stationary
  point") says:

  > "Both floors are genuinely active at u1 and ū ($\alpha,\beta>0$);
  > $\beta$ at u2 is thin (1.2e-04) and is [heuristic] there. The
  > active-floor claim (B1 §4.3, [conjectural] in general) *holds at
  > these three points*."

  KKT multipliers $\alpha,\beta>0$ at the *symmetric candidate point*
  show that point is a KKT point of the inequality-constrained problem
  with both constraints active. They do **not** show the *global*
  minimiser of the inequality-constrained problem lies on the equality
  surfaces. So this is an assertion backed by multipliers at one
  candidate + numerics, not a proof [proved].

The paper itself (§3, after Definition 2.1) asserts:

> "The entropy floors are active at the optimum: the Fourier analysis
> of §6.1 shows the minimiser lies on the level curves $H(X)=u$,
> $H(Y)=v$, and the four-dimensional simplex search of §5, which allows
> $H(X)>u$ and $H(Y)>v$, cross-checks that restricting to the level
> curves misses nothing."

But §6.1 never proves it — it *assumes* the level curves ("At fixed
entropy $u$, the radius is a function of the angle") — and the 4-D
search is numerical corroboration, not a proof. The same unproved
assertion recurs in §3 ("the two agree at the optimum by the activity
of the floors") and in Theorem 2 (joint form), whose statement is
about the minimiser over $H(X)\ge u$, $H(Y)\ge v$ while §6.6 only
classifies the minimiser of $J$ over the square (the
equality-constrained problem). **The gap is load-bearing for the
theorem as stated** [proved].

### 1.2 Lemma 1 (floors active) [proved] — ready to paste

Work in nats for derivatives (signs are base-independent); the
statement is in bits. Write $p_j(r,\theta)=(1+2r\cos(\theta-2\pi j/3))/3$,
$c_j=\cos(\theta-2\pi j/3)$, and $h(r,\theta)=-\sum_j p_j\ln p_j$ for
the entropy in nats of \eqref{eq:fourier-pmf}. Let
$r_{\max}(\theta)=-1/(2\min_j c_j)$ be the largest radius with all
$p_j\ge 0$.

\begin{lemma}[Entropy floors are active]
\label{lem:floors}
Let $u,v\in(1,\log_2 3)$. Then
\[
  \min\{H(X+Y): H(X)\ge u,\ H(Y)\ge v\}
  = \min\{H(X+Y): H(X)=u,\ H(Y)=v\},
\]
and the minimum on the left is attained on the equality surfaces
$\{H(X)=u\}\times\{H(Y)=v\}$. In particular
$f_3(u,v)=\min\{H(P\ast Q): H(P)=u,\ H(Q)=v\}$.
\end{lemma}

\begin{proof}
The minimum on the left is attained (Cycle 1, B1): the feasible set
is compact and $H$ is continuous. Fix a minimiser $(\hat P,\hat Q)$
with Fourier parameters $(\hat r_P,\hat\theta_P)$,
$(\hat r_Q,\hat\theta_Q)$.

\textit{Step 1: $h$ is strictly decreasing in $r$ at fixed $\theta$.}
Differentiating $h(r,\theta)$ in $r$,
$\partial h/\partial r=-(2/3)V$ with
$V=\sum_j c_j\ln p_j$, since $\sum_j c_j=0$ kills the $+1$ terms.
And $V>0$ for $0<r\le r_{\max}(\theta)$: by the three-term Chebyshev
identity,
\[
  V=\sum_j c_j\ln p_j
  =\tfrac13\sum_{j<k}(c_j-c_k)(\ln p_j-\ln p_k)>0,
\]
since $\ln p_j$ is strictly increasing in $c_j$ and the $c_j$ are
not all equal. Hence $\partial h/\partial r<0$ on
$(0,r_{\max}(\theta)]$, so $h(\cdot,\theta)$ is strictly decreasing
on $[0,r_{\max}(\theta)]$.

\textit{Step 2: the level radius exists uniquely.}
$h(0,\theta)=\ln 3>u\ln 2$ (as $u<\log_2 3$), while
$h(r_{\max}(\theta),\theta)\le\ln 2<u\ln 2$ (as $u>1$ bit: at
$r_{\max}(\theta)$ one entry of $p$ is $0$, so at most two entries
are nonzero and $H\le\ln 2$). By continuity and Step 1 there is a
unique $r(\theta)\in(0,r_{\max}(\theta))$ with $h(r(\theta),\theta)
=u\ln 2$, and $h(r,\theta)\ge u\ln 2$ iff $r\le r(\theta)$. The same
holds for $v$.

\textit{Step 3: moving to the level curve cannot increase the
objective.} For fixed angles, $H(P\ast Q)=h(R,\Phi)$ with
$R=r_Pr_Q$, $\Phi=\theta_P+\theta_Q$ by \eqref{eq:conv-fourier}.
Step 2 gives $\hat r_P\le r(\hat\theta_P)$ and
$\hat r_Q\le r(\hat\theta_Q)$. The pair $(P',Q')$ with the same
angles and radii $(r(\hat\theta_P),r(\hat\theta_Q))$ satisfies
$H(P')=u$, $H(Q')=v$, and
\[
  H(P'\ast Q')
  =h\bigl(r(\hat\theta_P)r(\hat\theta_Q),\hat\theta_P+\hat\theta_Q\bigr)
  \le h(\hat r_P\hat r_Q,\hat\theta_P+\hat\theta_Q)
  =H(\hat P\ast\hat Q),
\]
because $r(\hat\theta_P)r(\hat\theta_Q)\ge\hat r_P\hat r_Q$ and
$h(\cdot,\Phi)$ is strictly decreasing on $[0,R_{\max}(\Phi)]$ by
the same argument as Step 1 (the convolution's pmf has the same
Fourier form). Hence $(P',Q')$ is also a minimiser, and it lies on
the equality surfaces. \qed
\end{proof}

Remarks. (a) The lemma is stated for $u,v\in(1,\log_2 3)$; the
paper needs it at $u_1=1.4920$, $\bar u=1.55690432$, $u_2=1.5848$,
$v=1.1514$, all in that interval. The lower bound $u>1$ is what
makes Step 2 work; at $u\le 1$ the level curve need not exist for
all $\theta$. (b) The same argument with $r$ replaced by $R$ is
Step 1 applied to the convolution. (c) An equivalent form of Step 1
is majorization: the sorted partial sums of $p(r)$ are nondecreasing
in $r$ (the ordering of the $p_j$ is fixed by the ordering of the
$c_j$), so $p(r_2)$ majorizes $p(r_1)$ for $r_2>r_1$ and $H$ is
strictly Schur-concave; the Chebyshev form above is the proof used.
(d) Subtlety checked: just below $r_{\max}(\theta)$ the entropy can
exceed $\ln 2$ by $\sim10^{-8}$ (the $-p\log p$ term of the vanishing
entry); the proof uses only the value \textit{at} $r_{\max}(\theta)$,
where one entry is exactly $0$, so $H\le\ln 2$ there. See §1.3.

### 1.3 Numerical verification of the lemma's steps

All recomputed (float64; margins are $O(1)$ except where noted).

- **Step 1** ($h$ strictly decreasing in $r$, $V>0$): at
  $\theta=0^\circ,5^\circ,15^\circ,30^\circ,45^\circ,55^\circ,60^\circ$,
  $h(r,\theta)$ is strictly decreasing over
  $r\in\{0,\tfrac14,\tfrac12,\tfrac34,1\}\cdot r_{\max}(\theta)$,
  with $\min V=0.6931/0.6103/0.5120/0.4424/0.4135/0.4063/0.4055>0$.
  Sorted partial sums of $p(r)$ are nondecreasing in $r$ at
  $\theta=10^\circ,30^\circ,50^\circ$ (majorization form).
- **Step 2** ($h(r_{\max})\le1$ bit): values $0$, $0.4288$, $0.7440$,
  $0.9183$, $0.9827$, $0.9982$, $1.0000$ at the seven angles above.
  Level radius exists for all $\theta\in[0,\pi/3]$ at
  $u\in\{1.4920,1.55690432,1.5848\}$ and $v=1.1514$; at $\theta=0$,
  $r(0)=0.261735/0.142221/0.010632/0.569769$, matching $1-3t(u)$ from
  the paper's \eqref{eq:params} to 6 digits.
- **Step 3** (key step): at $(\theta_P,\theta_Q)=(20^\circ,10^\circ)$,
  $u=1.4920$, $v=1.1514$, raising $r_P$ from $0$ to the level radius
  lowers $H(P\ast Q)$ from $1.584963$ to $1.555383$ bits (decrease
  $0.029579$); raising both radii from half-level to level lowers it
  by $0.027748$. Over 300 random angle pairs the decrease from
  raising $r_P$ from $0$ to the level radius is always positive
  (minimum $0.017084$ bits).

### 1.4 Exact replacement text

\textbf{(a) §3, the paragraph after Definition~\ref{def:fq}} (paper
lines $\sim$232–238). Replace:

\begin{quote}
The infimum is attained: the set of pairs of distributions on a finite
group is compact and $H$ is continuous, so the infimum is a minimum.
The entropy floors are active at the optimum: the Fourier analysis of
\S\ref{sec:reduction} shows the minimiser lies on the level curves
$H(X) = u$, $H(Y) = v$, and the four-dimensional simplex search of
\S\ref{sec:numerical}, which allows $H(X) > u$ and $H(Y) > v$,
cross-checks that restricting to the level curves misses nothing. We
therefore work with $H(X) = u$, $H(Y) = v$ at the optimum.
\end{quote}

with Lemma~\ref{lem:floors} (statement + proof of §1.2 above),
followed by:

\begin{quote}
The infimum is attained: the set of pairs of distributions on a finite
group is compact and $H$ is continuous, so the infimum is a minimum.
Moreover the entropy floors are active at the optimum, for
$u,v\in(1,\log_2 3)$, by Lemma~\ref{lem:floors} below: the minimum
over $H(X)\ge u$, $H(Y)\ge v$ is attained on the level curves
$H(X)=u$, $H(Y)=v$. We therefore work with $H(X)=u$, $H(Y)=v$ at the
optimum. (The four-dimensional simplex search of \S\ref{sec:numerical},
which allows $H(X)>u$ and $H(Y)>v$, is numerical corroboration of the
same fact, not a substitute for the lemma.)
\end{quote}

\textbf{(b) §3, tensorization paragraph} (last sentence). Replace
"the two agree at the optimum by the activity of the floors, so the
distinction is immaterial here" with "the two agree at the optimum by
Lemma~\ref{lem:floors} (for $u,v\in(1,\log_2 3)$), so the distinction
is immaterial here".

\textbf{(c) §6.1, reduction} (paper line $\sim$597). After "At fixed
entropy $u$, the radius is a function of the angle, $r=r(\theta)$,
along the level curve $h(r,\theta)=u$; the level curve is smooth
wherever $u>1$", add: "Existence and uniqueness of $r(\theta)$ for
$u\in(1,\log_2 3)$ is Lemma~\ref{lem:floors} (Step 2); the level
curve is smooth by the implicit function theorem since
$\partial h/\partial r<0$ there (Step 1 of the same lemma)."

\textbf{(d) §6.6, Proof of Theorem~\ref{thm:joint}} (paper lines
$\sim$948–961). At the start of the proof, add: "By
Lemma~\ref{lem:floors} it suffices to minimise over the equality
surfaces $H(X)=u$, $H(Y)=v$; the rest of the proof classifies the
minimiser of $J$ on the square, which is exactly that problem."

---

## 2. §6.2 Proof 2 — every undefined symbol, with definitions

Proof 2 is paper lines 679–713. The following are used without an
explicit definition. ($U,V,G$ and $L_1,L_2,t$ are defined before
Proof 1, lines $\sim$640–665, and are fine; the reviewer's mention
of them is not sustained. $\zeta$ does **not** occur in Proof 2; it
occurs in Appendix D, §2.5 below.)

| Symbol | Where used | Definition (as it should appear) |
|---|---|---|
| $a_j$ | $\tilde D$ sum, $\rho(a)$, $E$ | $a_j=\cos(\theta-2\pi j/3)$ (the $c_j$ of §6.2) |
| $b_j$ | $\tilde D$ sum | $b_j=\sin(\theta-2\pi j/3)$ (the $s_j$ of §6.2) |
| $F(a)$ | $\tilde D$, $\ell_j$, $\rho(a)$, $F'(a_j)$ | $\Lambda(a)=\ln(1+2ra)$ — see collision note below; $\Lambda'(a)=2r/(1+2ra)$ |
| $\ell_j$ | $E$, $x,y,z$ | $\ell_j=\Lambda(a_j)=\ln(1+2ra_j)$ (so $\ell_j=\ln p_j+\ln 3$) |
| $\rho(a)$, $\rho_j$ | $E$, $\rho_0<\rho_1<\rho_2$ | $\varrho(a)=a\Lambda'(a)/\Lambda(a)$, $\varrho_j=\varrho(a_j)$ — see collision note below |
| $u$ (dummy) | $\rho'(u)$ formula | Rename the dummy to $\xi=2ra$; the entropy is $u$ |
| $y$ | "$y-z>0$, $x-y>0$" | $y=\ell_1$ (paper defines $x=\ell_0$, $z=\ell_2$ only) |
| $a_0>a_1>a_2$ | "$\rho_0<\rho_1<\rho_2$ (as $a_0>a_1>a_2$)" | For $\theta\in(0,\pi/3)$: $a_0=\cos\theta\in(\tfrac12,1)$, $a_1=\cos(\theta-\tfrac{2\pi}3)\in(-\tfrac12,\tfrac12)$, $a_2=\cos(\theta+\tfrac{2\pi}3)\in(-1,-\tfrac12)$; in particular $a_0>0>a_2$ |
| $C$ / "the denominator" | "The denominator is positive by a three-term Chebyshev identity" | The denominator is $V^2$ with $V=\sum_j a_j\Lambda(a_j)>0$ (proved in Proof 1 as $V=c_0L_1-c_2L_2>0$); equivalently $V=\tfrac13\sum_{j<k}(a_j-a_k)(\Lambda(a_j)-\Lambda(a_k))>0$ by Chebyshev, since $\Lambda$ is strictly increasing |
| $x>y>z$, $x>0>z$ | "$x=\ell_0>0$, $z=\ell_2<0$" | $x>y>z$ since $\Lambda$ is strictly increasing and $a_0>a_1>a_2$; $x>0>z$ since $\Lambda(0)=0$ and $a_0>0>a_2$ |

\textbf{Two notation collisions [proved].} (i) $F$ denotes both the
objective $F(\theta)=H(P_\theta\ast Q)$ and the auxiliary
$F(a)=\ln(1+2ra)$ in the same proof. (ii) $\rho$ denotes both the
convolution radius $\rho=s_0r$ (Proof 1) and the ratio function
$\rho(a)=aF'(a)/F(a)$ (Proof 2). Both must be renamed; $\Lambda(a)$
and $\varrho(a)$ are proposed (neither collides with $\Phi$, $\varphi$,
$L$, $f$, $g$ as used in the paper).

\textbf{Exact replacement text — insert at the start of Proof 2}
(after "Put $\mu=U/V=-G$"), replacing the paragraph from "The sign
of $\mathrm{d}\mu/\mathrm{d}r$…" through "…both terms strictly
negative" (paper lines $\sim$686–710):

\begin{quote}
Put $a_j=\cos(\theta-2\pi j/3)$ and $b_j=\sin(\theta-2\pi j/3)$
(the $c_j,s_j$ of \S\ref{sec:lemmaM}), and write
$\Lambda(a)=\ln(1+2ra)$ for the auxiliary logarithm, with
$\Lambda'(a)=2r/(1+2ra)$. Put $\ell_j=\Lambda(a_j)$ and
$\varrho(a)=a\Lambda'(a)/\Lambda(a)$, $\varrho_j=\varrho(a_j)$.
For $\theta\in(0,\pi/3)$ one has $a_0>a_1>a_2$ and $a_0>0>a_2$,
hence $\ell_0>\ell_1>\ell_2$ with $\ell_0>0>\ell_2$ (since $\Lambda$
is strictly increasing and $\Lambda(0)=0$). The sign of
$\mathrm{d}\mu/\mathrm{d}r$ is the sign of
\[
  \tilde D = \Bigl(\sum_j a_j b_j \Lambda'(a_j)\Bigr)
             \Bigl(\sum_j a_j \Lambda(a_j)\Bigr)
           - \Bigl(\sum_j b_j \Lambda(a_j)\Bigr)
             \Bigl(\sum_j a_j^2 \Lambda'(a_j)\Bigr),
\]
since $\mathrm{d}\mu/\mathrm{d}r=(\tilde D/r)/V^2$ with $V>0$
(Proof 1), and symmetrising the pairs $(j,k)$ with $(k,j)$ gives
$\tilde D=(\sqrt3/2)E$ with
\[
  E = \ell_0\ell_1(\varrho_0-\varrho_1)
    + \ell_0\ell_2(\varrho_2-\varrho_0)
    + \ell_1\ell_2(\varrho_1-\varrho_2).
\]
Here $\varrho(a)=2ra/((1+2ra)\ln(1+2ra))$; putting $\xi=2ra$,
$\varrho'(\xi)=[\ln(1+\xi)-\xi]/[(1+\xi)(\ln(1+\xi))^2]<0$ for
$\xi\ne0$, so $\varrho$ is strictly decreasing in $a$ and
$\varrho_0<\varrho_1<\varrho_2$ (as $a_0>a_1>a_2$), and
\[
  E = -Ax(y-z) + Bz(x-y) < 0
\]
with $A=\varrho_1-\varrho_0>0$, $B=\varrho_2-\varrho_1>0$,
$x=\ell_0>0$, $y=\ell_1$, $z=\ell_2<0$, $y-z>0$, $x-y>0$ --- both
terms strictly negative. The signs work because $x$ and $z$ have
opposite signs: the peaked/dipped asymmetry ($a_0>0>a_2$). The only
inequality used is $\ln(1+\xi)<\xi$. The denominator is $V^2>0$ by
Proof 1. This proof covers every peaked symmetric $Q$ (any
$s_0\in(0,1)$) and every $u$ with full level-curve reachability, in
particular every $u\in(1,\log_2 3)$.
\end{quote}

### 2.5 Appendix D (Lemma M enclosure + $\zeta$-inequality) — undefined symbols

The $\zeta$-paragraph (paper lines $\sim$1253–1271) uses the
following without definitions. (Definitions from C3-B §3.1–§3.5,
all [proved] there.)

| Symbol | Definition |
|---|---|
| $t$ | the symmetric parameter: $P_t=(1-2t,t,t)$ of §4.1 |
| $\varepsilon$ | $\varepsilon=1-3t\in(0,1)$ |
| $\eta(t)$, $H(\varepsilon)$ | $\eta(t)=t(1-2t)\ln((1-2t)/t)$ (nats); $H(\varepsilon)=\eta(t)$ |
| $Q(\varepsilon)$, $L(\varepsilon)$ | $Q(\varepsilon)=1+\varepsilon-2\varepsilon^2$; $L(\varepsilon)=\ln((1+2\varepsilon)/(1-\varepsilon))$; then $H(\varepsilon)=\tfrac19Q(\varepsilon)L(\varepsilon)$ |
| $\zeta(t)$ | $\zeta(t)=\lvert\eta'(t)\rvert/\eta(t)^2=3H'(\varepsilon)/H(\varepsilon)^2$ |
| $k$ | $k=1-3s=s_0$ (the $Q$-parameter; $s=t(v)$) |
| $w$ | $w=s+kt$ — the convolution parameter $t_2=s+t-3st$ of \eqref{eq:conv-t}; hence $1-3w=k\varepsilon$ |
| $A(\varepsilon)$ | $A(\varepsilon)=\varepsilon^2H'(\varepsilon)/H(\varepsilon)^2$ |
| $\tilde M(\varepsilon)$ | $\tilde M(\varepsilon)=(8\varepsilon^3+12\varepsilon-2)L^2+(3\varepsilon-24\varepsilon^2-6)L+18\varepsilon$ with $L=L(\varepsilon)$ |
| $N_2$, $P_2$, $L_-$ | $N_2$ is the numerator of $\tilde M''=3N_2/Q^2$; $P_2(\varepsilon)=16\varepsilon L_-^2+12(3-2\varepsilon-16\varepsilon^4)L_-+9\varepsilon(16\varepsilon^2-8\varepsilon-5)$ with $L_-=3\varepsilon-\tfrac32\varepsilon^2$ (a lower bound for $L$); $N_2\ge P_2>0$ on $(0,0.32]$ |
| $E(t)$ | $E(t)=k^2\zeta(w)-\zeta(t)$ |

\textbf{Exact replacement text — insert at the start of the
$\zeta$-paragraph} (before "The $\zeta$-inequality…"):

\begin{quote}
Write $t$ for the symmetric parameter of §4.1, $\varepsilon=1-3t$,
and $H(\varepsilon)=\eta(t)$ with
$\eta(t)=t(1-2t)\ln((1-2t)/t)$ (nats), so
$H(\varepsilon)=\tfrac19Q(\varepsilon)L(\varepsilon)$ with
$Q(\varepsilon)=1+\varepsilon-2\varepsilon^2$ and
$L(\varepsilon)=\ln((1+2\varepsilon)/(1-\varepsilon))$. Put
$\zeta(t)=\lvert\eta'(t)\rvert/\eta(t)^2
=3H'(\varepsilon)/H(\varepsilon)^2$, $k=1-3s=s_0$, and $w=s+kt$
(the convolution parameter $t_2$ of \eqref{eq:conv-t}, so
$1-3w=k\varepsilon$).
\end{quote}

\textbf{Appendix F (g$''$ sign pattern).} The paragraph beginning
"Let $\varepsilon=1-3t$ and $H(\varepsilon)=\eta(t)$ with
$\eta(t)=\frac19Q(\varepsilon)L(\varepsilon)$" uses $Q$ and $L$
without definitions; insert the same $Q(\varepsilon)$,
$L(\varepsilon)$ definitions there (they are the ones above).
The symbols $h(\varepsilon)=H(\varepsilon)/\varepsilon$,
$K(\varepsilon)$, $D$, $m(\varepsilon)$,
$\tilde\varepsilon(\varepsilon)$ in that appendix are defined
in-line or in C3-B §2.2–2.3; no further fix needed there.

\textbf{Appendix D, $K$-factorisation paragraph.} "$A=\sum_j\sin_j
\ln(1+2r\cos_j)$" and "$B=\sum_j\cos_j\ln(1+2r\cos_j)$" use
$\sin_j,\cos_j$, which are not the paper's notation: replace with
$A=\sum_j s_j\ln(1+2rc_j)$ and $B=\sum_j c_j\ln(1+2rc_j)$ with $s_j,
c_j$ as defined in §6.2.

---

## 3. §6.3 boundary — the paper names the wrong $\mu$ on one edge

### 3.1 What the paper says, and what is wrong

Paper, Proposition 3 (Boundary), proof sketch:

> "The edges $\theta_P=\pi/3$ and $\theta_Q=\pi/3$ use
> $\mu(R,\Phi)>0$ against $\mu_P<0$ (periodicity and oddness of
> $\mu$ in $\theta$, together with Lemma~\ref{lem:mu-neg})."

Cycle 4, §2.3 says the same for the $\theta_Q=\pi/3$ case ("The edge
$\theta_Q=\pi/3$ case uses $\mu(R,\Phi)>0$ vs $\mu_P<0$ (periodicity
+ oddness + Lemma 1) — audited by hand, correct").

The comparison is correct on the edge $\theta_Q=\pi/3$ [proved]:
there $\Phi=\theta_P+\pi/3\in(\pi/3,2\pi/3)$ for
$\theta_P\in(0,\pi/3)$, so $\mu(R,\Phi)>0$ (by $2\pi/3$-periodicity
and oddness of $\mu$ in $\theta$, with Lemma $\mu<0$), while
$\mu_P=\mu(r_P,\theta_P)<0$; hence
$\operatorname{sign}(\partial J/\partial\theta_P)
=\operatorname{sign}(\mu(R,\Phi)-\mu_P)>0$ on the edge interior.

But on the edge $\theta_P=\pi/3$ the paper's wording is **wrong**
[proved]: there $\mu_P=\mu(r_P,\pi/3)=0$ exactly, because the
factorisation $|\mu(r,\theta)|=\frac r2\sin 3\theta\cdot\kappa(r,\theta)$
gives $\sin 3\theta_P=\sin\pi=0$. So "$\mu_P<0$" is false on that
edge, and the comparison that works there is $\mu(R,\Phi)>0$ against
$\mu_Q<0$ (with $\Phi=\pi/3+\theta_Q$). The reviewer located the
issue on the wrong edge, but the issue is real: the paper's symmetric
wording names $\mu_P$ for both edges, and it is false for one of them.

Recomputed (float64): $\mu(r,\pi/3)=2.4\times10^{-16}\approx0$,
$\mu(r,0)=0$, $\mu(r,2\pi/3)=0$; $\mu(r,\theta)<0$ on $(0,\pi/3)$
(e.g. $-0.038/-0.100/-0.129/-0.084/-0.030$ at
$5^\circ/15^\circ/30^\circ/45^\circ/55^\circ$) and $>0$ on
$(\pi/3,2\pi/3)$ (mirror values). On the edge $\theta_Q=\pi/3$,
$\mu(R,\Phi)-\mu_P=+0.055/+0.144/+0.187/+0.123/+0.044$ at
$\theta_P=5^\circ/15^\circ/30^\circ/45^\circ/55^\circ$ (all $>0$),
with $\mu_Q=0$ there. On the edge $\theta_P=\pi/3$,
$\mu(R,\Phi)-\mu_Q=+0.141/+0.339/+0.366/+0.214/+0.074$ at
$\theta_Q=5^\circ/15^\circ/30^\circ/45^\circ/55^\circ$ (all $>0$),
with $\mu_P=0$ there. So both edge arguments are sound once the
right $\mu$ is named [proved, numerically confirmed; the analytic
signs are periodicity + oddness + Lemma $\mu<0$ as stated].

The $\theta_P=0$ and $\theta_Q=0$ edges (Lemma M with roles swapped,
using $P\ast Q=Q\ast P$) are unaffected.

### 3.2 Exact replacement text

Replace the proof sketch of Proposition 3 (Boundary) with:

\begin{quote}
The edges $\theta_P=0$ and $\theta_Q=0$ follow from
Lemma~\ref{lem:M} (fixed symmetric $Q$, respectively fixed symmetric
$P$, using $P\ast Q=Q\ast P$). On the edge $\theta_Q=\pi/3$,
$\Phi=\theta_P+\pi/3\in(\pi/3,2\pi/3)$ for $\theta_P\in(0,\pi/3)$,
so $\mu(R,\Phi)>0$ by $2\pi/3$-periodicity and oddness of $\mu$ in
$\theta$ together with Lemma~\ref{lem:mu-neg}, while
$\mu_P=\mu(r_P,\theta_P)<0$; hence
$\operatorname{sign}(\partial J/\partial\theta_P)
=\operatorname{sign}(\mu(R,\Phi)-\mu_P)>0$ on the edge interior.
On the edge $\theta_P=\pi/3$ the same argument with the roles
exchanged gives $\partial J/\partial\theta_Q>0$, comparing
$\mu(R,\Phi)>0$ against $\mu_Q<0$ (note $\mu_P=0$ on this edge,
since $\sin 3\theta_P=0$). Hence $J$ is strictly increasing along
all four edges away from $(0,0)$, and $(0,0)$ is the unique minimiser
of $J$ on the boundary.
\end{quote}

---

## 4. §4.1 terminology — "symmetric" conflates two reflection axes

### 4.1 The problem

§4.1 defines: "A distribution on $\Z/3\Z$ is \emph{symmetric} if it
is invariant under the reflection $x\mapsto -x$, i.e.\ of the form
$P_t=(1-2t,t,t)$." But §6.1 then says: "A distribution is symmetric
($P_t$ of §4) exactly when $\theta=0$ (the peaked case, $r=1-3t$) or
$\theta=\pi/3$ (the dipped case)." The $\theta=\pi/3$ distributions
are **not** $P_t$ [proved]: at $\theta=\pi/3$,
$p_0=p_1=(1+r)/3$, $p_2=(1-2r)/3$, i.e.\ the form $(t,t,1-2t)$ with
$t=(1+r)/3$ — a \textit{rotation} of $P_t$, invariant under
$j\mapsto 1-j$, \textit{not} under $j\mapsto -j$ (which would require
$p_1=p_2$). Verified numerically: at $r=0.25$, $\theta=\pi/3$ gives
$(0.4167,0.4167,0.1667)$, fixed by $j\mapsto1-j$ and not by
$j\mapsto -j$; at $\theta=20^\circ$ all three entries are distinct
($0.4899,0.3044,0.2057$).

The correct statement [proved]: $P$ with Fourier angle $\theta$ is
invariant under the reflection $x\mapsto -x+b$ iff
$\theta\equiv\pi b/3\pmod\pi$. Proof: $p_j=p_{b-j}$ for all $j$
means $\cos(\theta-2\pi j/3)=\cos(\theta-2\pi b/3+2\pi j/3)$ for
$j=0,1,2$; at $j=0$, $\cos\theta=\cos(\theta-2\pi b/3)$, so
$\theta-2\pi b/3\equiv\pm\theta$; the $+$ case forces $\sin\theta=0$
and is subsumed by the $-$ case, which gives
$2\theta\equiv2\pi b/3\pmod{2\pi}$. Hence, mod $2\pi/3$ (the
rotation period), a distribution is reflection-symmetric iff
$\theta\equiv0$ (peaked, axis $j\mapsto -j$) or $\theta\equiv\pi/3$
(dipped, axis $j\mapsto1-j$); for other $\theta$ no reflection fixes
it. Every distribution on $\Z/3\Z$ is of the Fourier form
\eqref{eq:fourier-pmf} — that form is a parametrisation of \textit{all}
distributions (the inverse DFT), not a restriction to symmetric ones;
the paper's wording is consistent with this but never says it.

Consequence for §4.1's "The convolution of two symmetric
distributions is symmetric": true as stated for two \textit{peaked}
symmetric distributions (both invariant under $j\mapsto -j$), which
is all §4 uses ($f_{\mathrm{sym}}$ is built from two $P_t$'s). It
does not hold for mixed axes in general and should be qualified.

### 4.2 Exact replacement text

\textbf{(a) §4.1, first paragraph.} Replace "A distribution on
$\Z/3\Z$ is \emph{symmetric} if it is invariant under the reflection
$x\mapsto -x$, i.e.\ of the form $P_t=(1-2t,t,t)$ for some
$t\in[0,1/3]$." with:

\begin{quote}
A distribution on $\Z/3\Z$ is \emph{symmetric} if it is invariant
under some reflection $x\mapsto -x+b$, i.e.\ if two of its entries
are equal. The \emph{peaked} symmetric distributions are
$P_t=(1-2t,t,t)$ for $t\in[0,1/3]$, invariant under $j\mapsto -j$;
their rotations $(t,1-2t,t)$ and $(t,t,1-2t)$ are the
\emph{dipped} symmetric distributions, invariant under
$j\mapsto2-j$ and $j\mapsto1-j$ respectively. In Fourier terms
(see \S\ref{sec:reduction}), a distribution is symmetric exactly
when $\theta\equiv0$ (peaked) or $\theta\equiv\pi/3$ (dipped)
modulo $2\pi/3$; for other $\theta$ all three entries are distinct.
\end{quote}

\textbf{(b) §4.1, convolution sentence.} Replace "The convolution of
two symmetric distributions is symmetric, with the parameter law"
with "The convolution of two peaked symmetric distributions is peaked
symmetric, with the parameter law".

\textbf{(c) §6.1, reduction paragraph.} Replace "A distribution is
symmetric ($P_t$ of \S\ref{sec:counterexample}) exactly when
$\theta=0$ (the peaked case, $r=1-3t$) or $\theta=\pi/3$ (the dipped
case)." with:

\begin{quote}
A distribution is symmetric (in the sense of §4.1) exactly when
$\theta=0$ (the peaked case, $P_t$ with $r=1-3t$) or $\theta=\pi/3$
(the dipped case, the rotation $(t,t,1-2t)$ with $t=(1+r)/3$).
Every distribution on $\Z/3\Z$ is of the Fourier form
\eqref{eq:fourier-pmf} for some $(r,\theta)$; the form parametrises
all distributions, not only symmetric ones.
\end{quote}

---

## 5. Diagonal (D) — the corollary claim is false; (D) is not load-bearing

### 5.1 The objection is correct [proved]

Paper (§6.3, after Proposition 4): "On $(0,\pi/6]$ the sign of $D'$
reduces to the inequality \eqref{eq:diag-D}, which holds numerically
with a ratio margin of about $2\times$ but is not proved here; it
follows as a corollary of the global minimum being $(0,0)$
(§\ref{sec:assembly})." And §6.6: "the diagonal inequality
\eqref{eq:diag-D} on $(0,\pi/6]$ follows as a corollary."

This does not follow. If $(0,0)$ is the unique global minimiser of
$J$ on the square, then $D(\theta)=J(\theta,\theta)>D(0)$ for
$\theta>0$ — a statement about \textit{values}. It does not imply
$D'(\theta)>0$ — a statement about \textit{monotonicity} along the
diagonal. A 1-D function can have its unique global minimum at $0$
and still fail to be monotone on $(0,\pi/6]$ (a local maximum of $D$
at some $\theta_0>0$ is not a critical point of $J$, so nothing in
the classification rules it out). The reviewer is correct [proved].

Recomputed (finite differences on $J(\theta,\theta)$, $u_1$ corner):
$D'>0$ on the whole of $(0,\pi/3)$ numerically ($+0.0051/+0.0102/
+0.0149/+0.0186/+0.0208/+0.0213/+0.0201/+0.0176/+0.0140/+0.0097/
+0.0050/+0.0010$ bits/rad at $5^\circ/10^\circ/\dots/59^\circ$), and
$D'(\pi/3)\approx2.9\times10^{-7}\approx0$ as it must be (both
partials vanish there, since $\mu(R,2\pi/3)=\mu_P=\mu_Q=0$). So the
proved half should read $D'>0$ on $(\pi/6,\pi/3)$, \textbf{not}
$(\pi/6,\pi/3]$ — the paper's interval includes the endpoint where
$D'=0$ (same error in Cycle 4, §2.3: "Diagonal [proved on
$(\pi/6,\pi/3]]$"). And (D) itself holds numerically on $(0,\pi/6]$
with ratio $(|\mu_P|+|\mu_Q|)/(2|\mu(R,2\theta)|)=2.00/2.06/2.30/
2.80/3.90/7.35$ at $\theta=2^\circ/5^\circ/10^\circ/15^\circ/20^\circ/
25^\circ$ (consistent with the paper's "$\sim2\times$ margin"), but
it is \textbf{not proved} [heuristic, numerically confirmed].

### 5.2 (D) is not load-bearing [proved]

\texttt{eq:diag-D} is referenced exactly twice in the paper: its
definition (§6.3, line 808) and the false corollary claim (§6.6,
line 959). The assembly (Proof of Theorem~\ref{thm:joint}) uses only
compactness/continuity, no interior critical point (Triangle +
necessary condition + enclosure), and the boundary proposition. The
Hessian is already marked "corroboration only". Nothing in the proof
of the main theorem depends on (D). A proof of (D) would be a new
lemma (in $\kappa$-form it is $4r_Pr_Q\cos3\theta\cdot\kappa(R,2\theta)
<r_P\kappa_P+r_Q\kappa_Q$, needing $\kappa$-bounds with the right
monotonicity in $r$ and $\theta$ that the paper does not establish);
it is out of scope for this fix, and unnecessary.

### 5.3 Exact replacement text

\textbf{(a) §6.3, diagonal paragraph.} Replace from "On the diagonal
$\theta_P=\theta_Q=\theta$…" through "…follows as a corollary of the
global minimum being $(0,0)$ (§\ref{sec:assembly})." with:

\begin{quote}
On the diagonal $\theta_P=\theta_Q=\theta$, write
$D(\theta)=J(\theta,\theta)$. Then $D'(\theta)>0$ on $(\pi/6,\pi/3)$
(there $\Phi=2\theta$ gives $\mu(R,\Phi)>0$ while $\mu_P,\mu_Q<0$),
and $D'(\pi/3)=0$ (both partials vanish there). On $(0,\pi/6]$ the
sign of $D'$ reduces to the inequality
\begin{equation}
\label{eq:diag-D}
  2\,|\mu(R,2\theta)| < |\mu_P| + |\mu_Q|,
\end{equation}
which holds numerically with a ratio margin of about $2\times$ but
is not proved here. It is not needed for the assembly of
\S\ref{sec:assembly}, and it does not follow from the global minimum
being $(0,0)$: global minimality at the corner gives
$D(\theta)>D(0)$ for $\theta>0$, not monotonicity of $D$ along the
diagonal.
\end{quote}

\textbf{(b) §6.6, Proof of Theorem~\ref{thm:joint}.} Delete the
sentence "The Hessian of Proposition~\ref{prop:hessian} is
corroboration only, and the diagonal inequality \eqref{eq:diag-D} on
$(0,\pi/6]$ follows as a corollary." and replace with: "The Hessian
of Proposition~\ref{prop:hessian} is corroboration only, and the
diagonal inequality \eqref{eq:diag-D} on $(0,\pi/6]$ is a numerical
observation, not used here."

---

## 6. Summary of required edits (for the parent / paper agent)

1. **§3 + §6.1 + §6.6:** insert Lemma 1 (floors active) + proof;
   fix the two assertions that currently assume it. This is the only
   load-bearing fix in this report.
2. **§6.2 Proof 2:** insert the definitions paragraph; rename
   $F(a)\to\Lambda(a)$, $\rho(a)\to\varrho(a)$, dummy $u\to\xi$;
   define $y=\ell_1$; state $a_0>a_1>a_2$, $a_0>0>a_2$.
3. **Appendix D:** insert the $\zeta,w,k,t,\varepsilon,H,Q,L,A,
   \tilde M,N_2,P_2,E$ definitions; fix $\sin_j,\cos_j\to s_j,c_j$.
   **Appendix F:** define $Q(\varepsilon),L(\varepsilon)$ where first
   used.
4. **§6.3 boundary proof sketch:** split the two $\pi/3$ edges;
   $\theta_P=\pi/3$ compares $\mu(R,\Phi)>0$ against $\mu_Q<0$
   ($\mu_P=0$ there).
5. **§4.1 + §6.1:** "symmetric" = two entries equal (some reflection);
   peaked $P_t$ vs dipped rotation $(t,t,1-2t)$; dipped parameter
   $t=(1+r)/3$; Fourier form parametrises all distributions.
6. **§6.3 diagonal + §6.6:** delete the false corollary claim; (D)
   is an unproved numerical observation, not used; proved half is
   $(\pi/6,\pi/3)$, not $(\pi/6,\pi/3]$.

Nothing in this report requires re-running the enclosure or the Lean
formalisation. The floors lemma is elementary (Chebyshev + IVT) and
independent of Agent A's phase-domain question.
