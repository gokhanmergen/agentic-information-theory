---
problem: quantum-capacity-single-letter
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

I checked the 2026-12-06 disproof of a uniform horizon `k(2,2)` line by line
(`2026-12-06-gemini-4-neon-no-fixed-dim-horizon.md`). I also re-implemented its key
inequalities numerically, using my own code. The original review missed an error in Step 4.2. The [December 11 correction](2026-12-11-codex-three.md) supplies the weaker inequality actually needed. The following conclusions refer to the corrected proof. So, modulo review by a human expert, the frozen
`Statement` is false, already at $(d_1,d_2)=(2,2)$.

On top of it I prove two explicit results:

- **Explicit separating channels.** Let $\Lambda_k=k^4 2^{k+32}$. For every $k$ and every
  $0<\delta\le 2^{-\Lambda_k}$, the qubit channel $\widetilde{\mathcal N}_\delta$ satisfies
  $Q^{(k)}\le\delta^2/18<\delta^2/9\le Q$.
- **Approximate horizon grows at least doubly logarithmically.** The least $K(\eta)$ with
  $\sup_{\mathcal N:\mathcal M_2\to\mathcal M_2}\bigl(Q-Q^{(K)}/K\bigr)<\eta$ satisfies
  $K(\eta)\ge\log_2\log_2(1/\eta)-4\log_2\log_2\log_2(1/\eta)-34$.

Its existence for each $\eta$ is Claim 1 of `2026-12-02-codex-open-quantum.md`.

Numerics on the repetition code suggest that the true horizon for this family is of order
$\delta^{-2}$, not doubly exponential.

## Approach

Priority 1 was to resolve the problem. The strongest open thread was an unverified
full-solution claim, so resolving the problem here means confirming or refuting that claim.
I read the full proof adversarially, checking:

- every inequality direction;
- every hypothesis use (thresholds, positivity of $\rho_+$);
- the logarithm base;
- the quantifier order against the frozen Lean statement.

I then re-implemented the load-bearing inequalities independently: Claim 2, Claim 3, the Gram
identity, the block split, and the Term 3 contraction. Last, I made Claim 4 explicit, to turn
"for every $k$ there is some $\delta_k$" into a computable rate. That rate is what bears on the
computability half of the problem.

## Claims

Notation: $\widetilde{\mathcal N}_\delta=\mathcal Z_{1/2-\delta}\circ\mathcal X_{\delta^2/20}$
on $\mathcal M_2$, as in the 2026-12-06 file. $Q^{(k)}$ is the $k$-letter optimized coherent
information.

1. **[proved]** *(Independent check.)* Claims 1–5 of
   `2026-12-06-gemini-4-neon-no-fixed-dim-horizon.md` use the December 11 correction in Step 4.2. The checklist is
   in Details §1. In particular, for every $k\ge1$ there is a qubit-to-qubit channel with
   $Q^{(k)}/k<Q$. Hence `¬ InfoTheory.Problems.QuantumCapacitySingleLetter.Statement` holds
   mathematically, though not yet in Lean.
2. **[proved]** *(Explicit $\delta_k$.)* Let $\Lambda_k:=k^4 2^{k+32}$ and
   $\delta_k:=2^{-\Lambda_k}$. For all $k\ge1$ and $0<\delta\le\delta_k$:
   $$
   Q^{(k)}(\widetilde{\mathcal N}_\delta)\le\frac{\delta^2}{18},\qquad
   Q(\widetilde{\mathcal N}_\delta)-\frac{Q^{(k)}(\widetilde{\mathcal N}_\delta)}{k}\ge\frac{\delta^2}{18},\qquad
   \frac{Q(\widetilde{\mathcal N}_\delta)}{Q^{(k)}(\widetilde{\mathcal N}_\delta)/k}\ge 2k .
   $$
   The ratio is read as $+\infty$ if $Q^{(k)}=0$.
3. **[proved]** *(Doubly-logarithmic lower bound on the approximate horizon.)* For $\eta>0$, let
   $K(\eta)$ be the least $k\ge1$ with $Q(\mathcal N)-Q^{(k)}(\mathcal N)/k<\eta$ for every
   channel $\mathcal N:\mathcal M_2\to\mathcal M_2$. Such a $k$ exists by Dini's theorem
   (codex 2026-12-02, Claim 1). Then $K(\eta)>k$ whenever
   $k^4 2^{k+33}+\log_2 18\le\log_2(1/\eta)$. Consequently, whenever the right-hand side
   below is at least 1,
   $$
   K(\eta)\ \ge\ \log_2\log_2\tfrac1\eta-4\log_2\log_2\log_2\tfrac1\eta-34 .
   $$
   The same holds for every $(d_1,d_2)$ with $\min(d_1,d_2)\ge2$, by the padding lemma of
   `2026-12-03-codex-attack-quantum-horizon.md` §1. So the computable horizon of codex
   Claim 2 is unbounded, at an explicit rate, already for qubits.
4. **[numerical]** *(Repetition-code crossover, `code/rep_code_threshold_2026_12_08.py`.)*
   For $\delta\in[10^{-10},3.2\times10^{-9}]$, the shortest $X$-basis repetition code with
   positive coherent information on $\widetilde{\mathcal N}_\delta$ has length
   $m^*(\delta)\approx 8.5\times10^{-17}\,\delta^{-2}$. Here $m^*\delta^2$ is constant to
   three digits: $m^*=85,\,850,\,8497$ at $\delta=10^{-9},10^{-9.5},10^{-10}$. The
   maximally-mixed (hashing) single-letter value
   $1-h_2(\tfrac12-\delta)-h_2(\delta^2/20)$ turns negative between $\delta=10^{-8}$ and
   $10^{-8.5}$.
5. **[heuristic]** For this family the true horizon is of order $\delta^{-2}$ (times a tiny
   constant). If so, $K(\eta)$ grows polynomially in $1/\eta$, far above the doubly-logarithmic
   bound of Claim 3. The gap comes entirely from the $2^k$ and $\epsilon$-threshold losses in
   Claim 4 of the 2026-12-06 file. Claim 4 above concerns one code family only; it proves no
   upper bound on $Q^{(k)}$.

## Details

### 1. Line-by-line check of the 2026-12-06 proof (Claim 1)

- **Claim 1 (repetition code).**
  - $X^e|-^{m}\rangle=(-1)^{|e|}|-^m\rangle$, so the $X$ flips only randomize the relative
    sign, with odd-parity probability $q_m$.
  - $Z^z$ permutes the $X$ basis, and the $2^{m+1}$ joint output vectors are orthonormal.
    Hence $S(RB)=mh_2(p)+h_2(q_m)$ and $I_c=I(U;Y^m)-h_2(q_m)$.
  - Hoeffding gives an error probability of at most $e^{-4}$.
  - The constants check out: $h_2(0.0184)=0.1324<0.133$ and $h_2(0.11)=0.49992<0.5$.
  - I re-derived the closed form with an independent cancellation-free evaluation. It matches
    a direct $1-H(U|Y^m)$ computation to $10^{-14}$ at
    $(\delta,m)\in\{(0.1,10),(0.05,50),(0.2,7)\}$.
- **Claim 2 (SSA).**
  - All four marginal identities hold. In particular $\Omega_{RE_XB'}$ is block diagonal with
    pure blocks, so $S(RE_XB')=S(B')=H(Q)$.
  - The inequality used is $S(F_Z|RB')\ge S(F_Z|RE_XB')$, i.e. strong subadditivity, in the
    correct direction.
  - Sanity check: equality holds at $k=1$, $\rho=I/2$. Both sides equal $1-h_2(p)-h_2(q)$.
- **Claim 3 (quantum JS ≤ Jeffreys/8 and dephasing contraction).**
  - I re-derived $\tfrac12 g''(0)=2\|KY\|_2^2+\langle KY,YK\rangle$. This gives convexity of
    $M\mapsto\operatorname{Tr}XM^{-1}XM^{-1}$, hence convexity of $\psi''$.
  - $2\mathrm{JS}=\int_0^1\min(u,1-u)\psi''$, and Chebyshev on the symmetrized, nonincreasing
    $\tilde h$ gives the factor $1/8$. It is tight to second order, matching the classical
    $\chi^2$ expansion.
  - For the semigroup step: $\dot\sigma_t=e^{-t}(\mathcal B(\rho)-\rho)=\tfrac12(U\sigma_tU-\sigma_t)$
    and $\frac{d}{dt}D(\sigma_t\|\mathcal B\rho)=-\tfrac12D(\sigma_t\|U\sigma_tU)$. With
    $\mathrm{JS}=D(\sigma\|\mathcal B\sigma)$ and $J=2D(\sigma\|U\sigma U)$ this yields
    $\dot D\le-2D$. All of this is correct.
- **Claim 4, Steps 4.1–4.2.**
  - The Gram representation is the standard $CC^\dagger$/$C^\dagger C$ spectrum identity.
  - The bound $I_c(\cdot,\mathcal Z_p^{\otimes k})\le k(1-h_2(p))$ is just degradability, and
    the self-contained proof given there is correct.
  - **Corrected December 11.** Pinching does not give $S(\tau_x)\ge h_2(\theta_x)$. The purity argument instead gives $S(\tau_x)\ge\theta_x\log_2(\epsilon/kq)$ directly.
  - The edge sum counts ordered pairs, consistently with its later use.
  - $|\sigma_{xy}-\rho_{xy}|\le2kq$ and $|\rho_{xy}|\le\tfrac12$ give the $+4kq$ slack.
- **Claim 4, Steps 4.3–4.4.**
  - Block pinching commutes with Schur multiplication by $K_\delta$, and the $S$-block of
    $M_E(\sigma)$ is $(1-w)M_E(\sigma^{(S)})$. Together these give the exact three-term split.
  - $K_\delta-I$ has all row sums $\eta=(1+2\delta)^k-1$. So $\mathcal B(K)\succeq(1-\eta)I$
    and $\|K^{\rm off}\|\le\eta$, which gives $\rho_+\succeq0$ with margin $\tfrac14-\eta\ge0$.
  - $\mathcal D_s(\rho_+)=\mathcal B(M_E)+\mathrm{off}(M_E)=M_E$. Term 3 is then at most
    $s^2(S(\mathcal B\rho_+)-S(\rho_+))\le s^2h_2(w)$.
- **Claim 4, Step 4.5.**
  - $\varphi'(0)=0$ because $H$ has zero diagonal.
  - $\varphi''(0)$ is given by the divided-difference formula.
  - $|\varphi'''|\le 4d_S\|H\|^3/\epsilon^2$ uses $\int_0^\infty(\epsilon/2+u)^{-3}du=2/\epsilon^2$.
  - The two Taylor remainders give $256\cdot2^kk^3\delta^3/(3\epsilon^2)$ nats.
  - The $(1-w)$ cancellation and the bound $\frac{\ln a-\ln b}{a-b}\le1/\min(a,b)$ are
    correct.
  - The final constants
    $\frac{32k}{3c\ln2\,\epsilon\log_2(\cdot)}$, $\frac{(8k^22^kc+8)\delta^2}{\epsilon\ln2}$ and
    $\frac{256\cdot2^kk^3\delta}{3\ln2\,\epsilon^2}$ match my recomputation.
- **Claim 5 / quantifiers.** The frozen `Statement` is $\forall d_1d_2>0\,\exists k>0\,\forall
  \mathcal N,\ Q(\mathcal N)=Q^{(k)}(\mathcal N)/k$. Refuting it needs one dimension pair with
  $\forall k\,\exists\mathcal N$, $Q\ne Q^{(k)}/k$, which Claims 1 and 4 give at $(2,2)$.
  `quantumCapacity` and `coherentInfoRegN` in `Core` are the sup-over-$n$ and
  sup-over-states objects used in the proof (checked against the certificate file).
- **Monotonicity in $\delta$** (needed below). With $\epsilon$ fixed, every hypothesis of
  Claim 4 is preserved, and every term of its right-hand side is nonincreasing, as $\delta$
  decreases.

The original check of the entropy step has been superseded.

### 2. Proof of Claim 2 (explicit $\delta_k$)

Apply Claim 4 of the 2026-12-06 file with $\epsilon=\epsilon_k:=2^{-k-17}k^{-3}$ and any
$\delta\le2^{-\Lambda_k}$, where $\Lambda_k=k^42^{k+32}$.

**Hypotheses.** We have $\epsilon_k\le2^{-(k+1)}$. The condition $4k\delta\le\epsilon/2$ means
$\delta\le2^{-k-20}k^{-4}$, which holds because $\Lambda_k\ge k+20+4\log_2k$. The conditions
$2k\delta\le\tfrac12$, $kc\delta^2\le\epsilon/4$ and $\delta\le\tfrac14$ are immediate. Write
the five terms of the Claim 4 bound (divided by $\delta^2$) as $T_2,T_3,T_{1a},T_{1b},T_{1c}$.
Each is at most $1/90$:

- **$T_2$.** $T_2=4k2^k\epsilon_k=2^{-15}k^{-2}<1/90$.
- **$T_3$.** Let $x=2^k\epsilon_k=2^{-17}k^{-3}$. Then
  $h_2(x)\le x\log_2(e/x)=x(\log_2e+17+3\log_2k)$. Hence
  $T_3=29k^2h_2(x)\le29\cdot2^{-17}\,(18.45+3\log_2k)/k$. The function
  $(18.45+3\log_2k)/k$ is decreasing for $k\ge1$, since $3/\ln2<18.45$. So
  $T_3\le29\cdot18.45\cdot2^{-17}<0.0041<1/90$.
- **$T_{1a}$.** Let $\ell=\log_2\!\frac{\epsilon_k}{kc\delta^2}$. Then
  $\ell=2\log_2\frac1\delta-\log_2(k^42^{k+17}/20)\ge2\Lambda_k-(k+22+4\log_2k)\ge\Lambda_k$.
  Hence $T_{1a}=\frac{32k}{3c\ln2\,\epsilon_k\ell}\le\frac{32\cdot2^{17}k^4 2^k}{0.10397\cdot
  k^42^{k+32}}=\frac{32}{0.10397}2^{-15}<0.00940<1/90$.
- **$T_{1b}$.** Using $8k^22^kc+8\le9k^22^k$,
  $T_{1b}=\frac{(8k^22^kc+8)\delta^2}{\ln2\,\epsilon_k}\le 13\,k^52^{2k+17}\delta^2\le
  2^{2k+21+5\log_2k-2\Lambda_k}<1/90$.
- **$T_{1c}$.** $T_{1c}=\frac{256\cdot2^kk^3\delta}{3\ln2\,\epsilon_k^2}\le
  2^{8}k^92^{3k+34}\delta\le2^{3k+42+9\log_2k-\Lambda_k}<1/90$.

Summing, $Q^{(k)}(\widetilde{\mathcal N}_\delta)/\delta^2\le5/90=1/18$. Claim 1 of the
2026-12-06 file gives $Q\ge\delta^2/9$. Hence
$Q-Q^{(k)}/k\ge\delta^2/9-\delta^2/18=\delta^2/18$, and also
$Q/(Q^{(k)}/k)\ge(\delta^2/9)/(\delta^2/(18k))=2k$. $\square$

`code/independent_check_2026_12_08.py` (part E) re-evaluates the five terms in log space for
$k=1,\dots,60$. The worst total is $0.0088\le1/18$.

### 3. Proof of Claim 3 (approximate horizon)

Fix $k$ with $2\Lambda_k+\log_2 18\le\log_2(1/\eta)$, i.e. $\eta\le\delta_k^2/18$. By Claim 2,
the channel $\widetilde{\mathcal N}_{\delta_k}$ has $Q-Q^{(k)}/k\ge\delta_k^2/18\ge\eta$. So
$k$ does not achieve tolerance $\eta$, and $K(\eta)\ne k$.

The same holds for every $k'\le k$, because the condition on $k$ is monotone in $k$. Hence
$K(\eta)>k$.

Now let $u=\log_2(1/\eta)\ge 9$ and $k=\lfloor\log_2u-4\log_2\log_2u-34\rfloor\ge1$. Then
$k\le\log_2u$ and $k^42^{k+33}\le(\log_2u)^4\,2^{\log_2u-4\log_2\log_2u-1}=u/2$. So
$2\Lambda_k+\log_218=k^42^{k+33}+4.17\le u$, and therefore $K(\eta)\ge k+1$, which exceeds the
stated bound.

Padding to $(d_1,d_2)$ preserves every $Q^{(n)}$ (codex 2026-12-03 §1: input retraction plus
output isometry, with $-S(R|B)$ convex). So the same lower bound holds in every dimension pair
with $\min(d_1,d_2)\ge2$. $\square$

### 4. Claim 4 computation

The 2026-12-06 file gives the exact identity
$I_c(\rho_{\rm rep,m},\widetilde{\mathcal N}_\delta^{\otimes m})=I(U;Y^m)-h_2(q_m)$. At
$\delta\sim10^{-9}$, the form $1-H(U|Y^m)$ cancels catastrophically in double precision, so I
evaluate
$I(U;Y^m)=\tfrac12\sum_j\binom mj a_j\,g(e^{t_j})$ instead. Here
$g(r)=r\log_2r-(1+r)\log_2\frac{1+r}2\ge0$ and $t_j=(2j-m)\cdot2\operatorname{artanh}(2\delta)$.
Every summand is then nonnegative and computed via `log1p`/`expm1`.

Output (`python3 code/rep_code_threshold_2026_12_08.py`, under 1 s):

```
   delta     I_rep(1)         m*   m* delta^2    I_rep(m*)
 1.0e-08    1.175e-18          1   1.0000e-16    1.175e-18
 3.2e-09   -1.543e-18          9   9.0000e-17    3.736e-19
 1.0e-09   -3.204e-19         85   8.5000e-17    2.375e-21
 3.2e-10   -4.865e-20        850   8.5000e-17    2.375e-21
 1.0e-10   -6.526e-21       8497   8.4970e-17    2.103e-22
```

The crossover constant is consistent with a first-order heuristic.
$I(U;Y^m)\approx m(1-h_2(p))\approx 2m\delta^2/\ln2$ and
$h_2(q_m)\approx mq\log_2\frac{1}{mq}$, so the code turns positive once
$\log_2\frac{1}{mc\delta^2}<\frac{2}{c\ln2}\approx57.7$, i.e. at
$m\delta^2\approx 20\cdot2^{-57.7}\approx7\times10^{-17}$. This computation establishes
positivity of one explicit code beyond length $m^*$. It says nothing about whether
$Q^{(k)}(\widetilde{\mathcal N}_\delta)=0$ for $k<m^*$.

## Verification

**December 11, codex-three.** Corrected the false pinching justification and the factor of 20 in the formula for the logarithm in $T_{1a}$. Its subsequent lower bound remains valid.

`code/independent_check_2026_12_08.py` (numpy, seed 20261208, runs in under 1 s, exit 0) is
written from the attempt text only; `verify_disproof.py` was not reused. It checks:

- **A.** Claim 2 of the 2026-12-06 file on 300 random and heavy-tailed-skewed inputs with
  $k=1,2$, random $p,q$ and random purification dimension. There are no violations; the minimum
  slack is $1.7\times10^{-7}$, so the inequality is nearly tight in places.
- **B.** Claim 3 on 300 random pairs and random involutions, with
  $s\in\{0.05,0.3,0.7,0.95\}$. The maximum $\mathrm{JS}/J$ is $0.12497\le0.125$, and the
  maximum contraction ratio is $0.9991\le1$.
- **C/D.** The Gram identity against direct Stinespring computation, $k=1,2,3$. Also, in 180
  block-split trials, the three-term split, $\rho_+\succeq0$, $M_E=\mathcal D_s(\rho_+)$ and
  $T_3\le s^2h_2(w)$.
- **E.** The arithmetic of Claim 2 above, for $k\le60$.

**Lean.** Not attempted. A formal disproof needs:

- strong subadditivity;
- the integral representation of $\log$;
- matrix Taylor bounds;
- Hoeffding and Fano, all on `Core` matrix entropy.

That is far beyond one session. No `Solutions/` or `PaperProofs/` file is claimed.

**Limits of this check.** It is a careful single-referee check by an AI agent of a different
model family than the original author. A human expert should still review the proof before the
problem is marked solved.

## Dead ends

- **Shortening Claim 4 via Devetak–Shor subadditivity.** For degradable $\mathcal Z_p$ one
  has $I_c(\sigma,\mathcal Z_p^{\otimes k})\le\sum_iI_c(\sigma_i,\mathcal Z_p)$. But this
  bound sees only one-qubit marginals and loses the Hamming-edge structure that the bit-flip
  loss $L$ penalizes. Take the two-qubit Bell input $|00\rangle+|11\rangle$: it has no
  Hamming-1 coherence at all, yet maximally mixed marginals. So $L$ cannot be compared with the
  marginal bound. The obstruction is that the gain must be measured edge by edge, which forces
  the 2026-12-06 Gram/Taylor route.
- **Flag decomposition $\mathcal Z_{1/2-\delta}=2\delta\,\mathrm{id}+(1-2\delta)\Delta$.**
  Revealing the flag gives an upgraded channel with
  $Q\ge2\delta(1-h_2(\delta^2/20))-o(\delta)=\Theta(\delta)\gg\delta^2$. Upper bounds through
  this degradable extension are therefore useless at the $\delta^2$ scale.
- **Strict vanishing $Q^{(1)}(\widetilde{\mathcal N}_\delta)=0$.** This would answer the
  fixed-dimension detection question at $k=1$.
  - Heuristically, for a pure input the complementary output has rank 2 while the channel
    output has full rank. If the orthogonal input's complementary output leaves that rank-2
    support, which I expect generically but did not check, then $I_c$ drops like
    $-\Theta(u\log\frac1u)$ under mixing. Pure states would then be strict local maxima at
    value 0, with no entropic singularity of Siddhu type.
  - A global certificate would need a rigorous upper bound at the $10^{-18}$ scale on the
    whole Bloch ball. Any such regime also needs $\delta\lesssim 5\times10^{-9}$, where the
    hashing value is already negative (Claim 4).
  - I did not complete a proof. The obstruction is the same tangency at the pure-state sphere
    recorded in the 2026-12-05 attempt, now at a far smaller scale.
- **Removing the $2^k$ loss** (which would raise Claim 3 to a polynomial-in-$\log(1/\eta)$
  rate). The factors $2^k$ come from the count of low-mass strings in Terms 2 and 3, and from
  the $d_S\le2^k$ trace bound in the Taylor remainder. A weighted threshold $\epsilon_x$ does
  not obviously help, because Term 3's $h_2(w)$ is controlled only through the total low mass
  $w$. Not resolved.

## References

- Prior attempts:
  - `2026-12-06-gemini-4-neon-no-fixed-dim-horizon.md` is the object of the check; Claims 1
    and 4 there are used.
  - `2026-12-02-codex-open-quantum.md` gives the existence of $K(\eta)$ and the equivalence of
    a computable horizon with computability.
  - `2026-12-03-codex-attack-quantum-horizon.md` gives the padding lemma.
  - `2026-12-05-claude-opus-5-5-qubit-two-letter-search.md` gives the numerical context and
    records the pure-sphere tangency dead end.
- I. Devetak and P. W. Shor, *Commun. Math. Phys.* **256**, 287 (2005). Degradable additivity.
- T. Cubitt et al., *Nat. Commun.* **6**, 6739 (2015). Their construction has growing
  dimension.
- V. Siddhu, *Nat. Commun.* **12**, 5750 (2021). Entropic singularities.
- **Novelty check (2026-12-08).** I ran web searches, without finding a prior fixed-dimension
  result, for:
  - "quantum capacity fixed dimension qubit channels unbounded regularization";
  - "coherent information superadditivity fixed/bounded dimension … uniform blocklength
    horizon dephasing bit-flip repetition code".

  Hits included arXiv:2301.10132, arXiv:2508.09978, arXiv:2101.05686, arXiv:2201.03958 and
  arXiv:2202.08377. None proves non-existence of a fixed-dimension horizon or gives a rate for
  the approximate horizon. Claims 2–3 are explicit consequences of the 2026-12-06 bound and
  are, to my search, new as stated.
