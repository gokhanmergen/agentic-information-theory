---
problem: conditional-entropy-sharp-continuity
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an adversarial referee report on
`2026-12-07-claude-opus-5-5-qary-mi-second-order.md` (commit 47e40a84) and on
`lean/InfoTheory/PaperProofs/QaryMiSecondOrder.lean`. I wrote it in a fresh context.

**Verdict: the main theorem survives.** For $d \ge 3$ and $0<\varepsilon\le 1/4$,
$$2h(\varepsilon)+\varepsilon\log_2 C_d \;\le\; M_d(\varepsilon) \;\le\; 2h(\varepsilon)+\varepsilon\log_2\bigl(C_d+2\sqrt2(d-1)\sqrt\varepsilon+2(d-1)\varepsilon\bigr),$$
with $C_d=\max_{2\le k\le d-1}(k-1)(d-k)/k$.
- I re-derived every step of the proof.
- The Lean core states exactly the inequality the proof uses.
- Independent numerics found no counterexample.

**Corrections, applied in place in the original file:**
- **Range of improvement.** The upper bound beats the older $2h+\varepsilon\log_2 d$ only for small $\varepsilon$: $\varepsilon<1/8$ at $d=3$, and $\varepsilon<0.018$ at $d=20$. It is a coefficient theorem, not a uniform improvement on $(0,1/4]$.
- **Claim 5** is relabelled `[sketch]`. Its sub-claim $\max[H(B')-2H(m)]=\ln(1-1/s)$ was not proved by the cited Gibbs step alone; I supply the missing Pinsker argument.
- **Claim 7** is split. The certificate violation is `[proved]`. The statement $M^{\mathrm c}_3>M_3$ is `[heuristic]`, because it rests on optimizer values only.
- **Claim 6 numerics** are refined:
  - $\varepsilon_3\in(0.3330,0.3335)$, and the data fit $\varepsilon_3=1/3$;
  - $M_4=2h(\varepsilon)$ on all of $[0,1/2]$, up to saturation;
  - for $d=5$, block exactness holds up to $0.50$.
- **Wording.** The "coupling identity" is really a decomposition identity.

The original is now `community-reviewed`.

## Claims

1. **[proved] Definitions are consistent.**
   - $M_d(\varepsilon)=\sup\{|I(X;Y)_P-I(X;Y)_Q| : |\mathcal X|=d,\ |\mathcal Y|<\infty,\ \mathrm{TV}(P_{XY},Q_{XY})\le\varepsilon\}$. Here TV is $\tfrac12\ell_1$ on the *joint* law, and $d$ is the size of $X$. This is the Note's eq. (1) (`paper/binary-mi-exact-moduli/main.tex`, l. 59).
   - The Note remarks that $|\mathcal X|=d$ gives the same supremum as $\min(|\mathcal X|,|\mathcal Y|)=d$. That is also the problem file's setting, where $\varepsilon=\mathrm{TV}(P_{XY},Q_{XY})$ is restricted to $\le\varepsilon$.
   - The attempt's reduction to $P=\mathrm{diag}(p)$ on $[d]\times[d]$ with $I(P)\ge I(Q)$ is the Note's Theorem 1(1), applied after swapping $P$ and $Q$ if needed. It is Lean `mi_modulus_attained`.

2. **[proved] Claim 1 (identity) is correct.** I re-derived the three lines.
   - $H_P(X)=h+(1-\varepsilon)H(\hat c)+\varepsilon H(a')-H_P(E|X)$.
   - $H_Q(X)=(1-\varepsilon)H(\hat c)+\varepsilon H(r')+I_Q(E;X)$.
   - $H_Q(X|Y)=h-I_Q(E;Y)+\varepsilon H_{B'}(X|Y)-H_Q(E|XY)$, using $X=Y$ on $E=0$.
   - With $\varepsilon[H(r')-H_{B'}(X|Y)]=\varepsilon I(B')$, the stated identity follows.

   The nonnegativity checks hold whenever $\delta\le\varepsilon<1$:
   - $c=\min(p,\mathrm{diag}Q)\cdot\frac{1-\varepsilon}{1-\delta}\le\min(p,\mathrm{diag}Q)$, so $a,B\ge0$;
   - $\sum a=\sum B=\varepsilon$.

   On 40,000 fresh random instances with $d\in[2,6]$, the identity holds to $3.4\times10^{-15}$.

3. **[proved] Claim 2 (key inequality) is correct.**
   - *A part.* Drop $c_i\ln(p_i/c_i)\ge0$, then apply Jensen on the law $a'$.
   - *B part.* Three steps:
     - $I(E;X)=\varepsilon D(r'\|q_X)+(1-\varepsilon)D(\hat c\|q_X)$, and the second term is dropped;
     - the chain rule gives $D(B'\|r'\otimes k')+D(r'\|q_X)+D(k'\|q_Y)=D(B'\|q_X\otimes q_Y)$;
     - $H_Q(E|XY)$ lives on the diagonal only, where $Q_{ii}h(B_{ii}/Q_{ii})\ge B_{ii}\ln(Q_{ii}/B_{ii})$.
   - The weights satisfy $w>0$ on $\mathrm{supp}\,B'$. A positive $B_{xy}$ forces $q_X(x),q_Y(y)>0$.
   - The final sum is $\sum w=1-\sum_i q_X(i)q_Y(i)(Q_{ii}-B_{ii})/Q_{ii}=1-\Gamma$.
   - Numerically, the largest value of $\Delta I-\text{RHS}$ is $-6.6\times10^{-14}$, so the inequality is tight up to rounding near the block family.

4. **[proved] Claim 3 and the Lean match.** $\Gamma\ge\sum c_i^2$ holds because $q_X(i),q_Y(i)\ge Q_{ii}\ge c_i$.
   - `pi_bound` states $(\sum_i a_i/(c_i+a_i))(1-\sum_i c_i^2)\le C+2(d-1)\varepsilon+2(d-1)^2\theta+\varepsilon/\theta$. Its hypotheses are $c,a\ge0$, $\sum c=1-\varepsilon$, $\sum a\le\varepsilon$, $\theta>0$, $\varepsilon+d\theta<1$, and $C\ge(d-k)(k-1)/k$ for all $1\le k\le d$, with $d=$ `Fintype.card ι`.
   - Lean's $x/0=0$ matches the attempt's convention $0/0=0$.
   - `pi_bound_sqrt` sets $\theta=\sqrt\varepsilon/(\sqrt2(d-1))$, which gives exactly the excess $2\sqrt2(d-1)\sqrt\varepsilon+2(d-1)\varepsilon$. Its side condition holds for $d\ge3$ and $\varepsilon\le1/4$: there $d\theta\le\tfrac32\cdot\tfrac{1}{2\sqrt2}<0.54$.
   - `C_d` dominates the $k=1$ and $k=d$ terms, which are 0.
   - I re-ran `lake env lean InfoTheory/PaperProofs/QaryMiSecondOrder.lean` (exit 0, 21 s) and `lake env leanchecker InfoTheory.PaperProofs.QaryMiSecondOrder` (exit 0). The file contains a `run_cmd` axiom guard and has no `sorry`.
   - The entropy steps (Claims 1–2) are **not** in Lean. The end-to-end theorem is therefore not machine-checked, as the attempt says.

5. **[proved] The lower bound and the values of $C_d$ are correct.** Take $P=\mathrm{diag}(\tfrac{1-\varepsilon}{k}\mathbf 1_k,\tfrac{\varepsilon}{d-k}\mathbf 1_{d-k})$ and $Q=\tfrac{1-\varepsilon}{k}I_k+\tfrac{\varepsilon}{k(k-1)}(J_k-I_k)$.
   - $\mathrm{TV}=\varepsilon$, and $Q_X=Q_Y$ is uniform on $[k]$.
   - $\Delta I=2h(\varepsilon)+\varepsilon\log_2\frac{(k-1)(d-k)}{k}$, and this holds for every $\varepsilon\in[0,1]$.
   - $(k-1)(d-k)/k=d+1-(k+d/k)\le(\sqrt d-1)^2$.
   - $C_3=1/2$, so $\log_2 C_3=-1$. $C_4=1$ (at $k=2$; $k=3$ gives $2/3$), so $\log_2 C_4=0$. $C_5=3/2$, $C_6=2$, $C_7=8/3$.
   - My optimizer reproduces the block value to $10^{-14}$, for example $0.151586272$ at $(d,\varepsilon)=(3,0.01)$.

6. **[proved] Corollary (range of improvement).** The new upper bound is below $2h+\varepsilon\log_2 d$ iff $C_d+2\sqrt2(d-1)\sqrt\varepsilon+2(d-1)\varepsilon<d$.

   | $d$ | 3 | 4 | 5 | 6 | 10 | 20 |
   |---|---|---|---|---|---|---|
   | crossover $\varepsilon$ | 0.1250 | 0.0858 | 0.0682 | 0.0584 | 0.0343 | 0.0184 |

   At $d=3$ the crossover is exactly $1/8$: $4x^2+4\sqrt2x-5/2=0$ at $x=1/(2\sqrt2)$. For large $d$ it scales as $\asymp 1/(2d)$. For example, at $(d,\varepsilon)=(3,0.2)$ the new bound is 1.831, the old bound 1.761, and $\log_2 3=1.585$. The theorem is correct as stated, but its content is the linear coefficient, not the bound at moderate $\varepsilon$.

7. **[proved] Claim 7 (certificate).** I re-derived $c_0=-2\ln(1-\varepsilon)$, $L=\ln(1/\varepsilon)$ and $K=\ln(1/(2\varepsilon))$ as the partial derivatives of the degree-1 homogeneous gap $f(m,\alpha,\beta)$ at the interior block point $(1-\varepsilon,\varepsilon,\varepsilon)$. A linear majorant touching $f$ at an interior point must share its gradient.
   - For the pair $P=\mathrm{diag}(1,\varepsilon,\varepsilon)$, $Q=\mathrm{diag}(1,0,0)$, the violation is exactly $(1+2\varepsilon)\ln(1+2\varepsilon)+2\ln(1-\varepsilon)$ nats. This equals $\varepsilon^2+O(\varepsilon^3)$ and is positive on $(0,1/2)$: $2.48\times10^{-5}$, $9.80\times10^{-5}$ and $2.25\times10^{-3}$ at $\varepsilon=0.005, 0.01, 0.05$, matching the attempt.
   - "$M^{\mathrm c}_3>M_3$" is numerical only. I relabelled it `[heuristic]` in place.

8. **[heuristic] Claim 6 numerics, from an independent optimizer.**
   - **Parameterization.** The optimizer uses the attempt's own decomposition as an *unconstrained* parameterization. Vectors $u\in\mathbb R^d_{\ge0}$, $v\in\mathbb R^d_{\ge0}$ and $w\in\mathbb R^{d\times d}_{\ge0}$ give
     - $c=(1-\varepsilon)u/\sum u$, $a=\varepsilon v/\sum v$, $B=\varepsilon w/\sum w$;
     - $P=\mathrm{diag}(c+a)$ and $Q=\mathrm{diag}(c)+B$.

     Every feasible pair with $P$ diagonal and $\mathrm{TV}\le\varepsilon$ arises this way, and $\mathrm{TV}\le\varepsilon$ holds automatically.
   - **Search.** L-BFGS-B with bounds $\ge0$, so exact zeros are reachable. Settings: `ftol=1e-15`, `gtol=1e-12`. There were 30–150 starts, half of them perturbed block patterns for random $k$ and half random power-law Dirichlet starts. Seeds were 0 and 1.

   Results (bits):
   - **$d=3$.** The optimum equals $2h-\varepsilon$ to $10^{-15}$ at $\varepsilon\in\{0.01,0.05,0.1,0.2,0.3,0.32,0.33,0.333\}$. It exceeds the block value at the following radii:

     | $\varepsilon$ | 0.3335 | 0.334 | 0.335 | 0.336 | 0.338 | 0.34 | 0.35 | 0.4 |
     |---|---|---|---|---|---|---|---|---|
     | excess over block | $1.08\times10^{-7}$ | $1.73\times10^{-6}$ | $1.08\times10^{-5}$ | $2.76\times10^{-5}$ | $8.41\times10^{-5}$ | $1.71\times10^{-4}$ | $1.05\times10^{-3}$ | $1.55\times10^{-2}$ |

     The attempt's values at 0.35 and 0.4 are reproduced. The excess fits $3.9(\varepsilon-1/3)^2$, so $\varepsilon_3=1/3$ is the natural conjecture. At $1/3$ the block $P$ is exactly uniform.
   - **$d=4$.** The optimum equals $2h(\varepsilon)$ to $10^{-14}$ at $\varepsilon\in\{0.01,0.05,0.1,0.2,0.3,0.35,0.4,0.42,0.45,0.48,0.5\}$, with up to 150 random starts. The value reaches $\log_2 4=2$ at $\varepsilon=1/2$. **Conjecture:** $M_4(\varepsilon)=\min(2,2h(\varepsilon))$ for all $\varepsilon$. This contradicts the attempt's expectation of a regime change before saturation for $d=4$; that expectation is correct for $d=3$ only.
   - **$d=5$.** The optimum equals $2h+\varepsilon\log_2(3/2)$ at $\varepsilon\in\{0.01,\dots,0.5\}$. It exceeds it at $0.52$ (by $1.5\times10^{-3}$) and at $0.54$ and $0.56$, and saturates at $\log_2 5$ by about $0.6$. So $\varepsilon_5\in(0.50,0.52)$, which is **not** the point $3/5$ where the $k=2$ block $P$ becomes uniform. The uniform-$P$ heuristic is specific to $d=3$.
   - **$d=6$.** Block-exact at $\{0.01,0.05,0.1\}$.

   Unseeded random starts alone sometimes stall below the block value, for example at $d=5$, $\varepsilon\le0.2$. Block-seeded starts are needed. These are lower-bound searches: they cannot prove that $M_d$ equals the block value.

9. **[heuristic] No counterexample to the upper bound.**
   - Among 16,832 compressed instances ($d\in[3,6]$, $\varepsilon\le1/4$), the largest $\Delta I-\mathrm{UB}$ is $-7.7\times10^{-3}$ nats.
   - Among 60,000 *uncompressed* random pairs on $[d]\times[m]$ ($d\in[3,5]$, $m\in[2,6]$, $\mathrm{TV}\le1/4$), it is $-3.0\times10^{-4}$ nats.
   - Every optimizer value lies below the upper bound by at least $9\times10^{-3}$ bits.

## Novelty findings

**Searches.**
- Web searches on 2026-12-07 (extended mode): "tight uniform continuity bound mutual information total variation 2h", "sharp continuity bound mutual information alphabet size …", and Y. Zhang's Zenodo note.
- Full text of arXiv:2607.24687v2 (Berta–Costa Rico–Kossmann–Lami–Zeiss), searched for "mutual", "Smith" and "fibre".
- The abstract of arXiv:2611.28749.
- The problem file's reference list (Alhejji–Smith arXiv:1909.00787; Shirokov LMP 2023; BLT arXiv:2408.15226; Audenaert et al. arXiv:2408.15306; Zhang 2007; Winter 2016) and the prior attempts in this folder.

**What each source covers.**
- **Alhejji–Smith** treats only conditional entropy.
- **arXiv:2607.24687** treats quantum conditional entropy. Its only mutual-information statement concerns *channel* mutual information (the entanglement-assisted capacity) under diamond distance, as a corollary of the conditional-entropy bound. It has no state MI modulus.
- **Shirokov and Winter** give Alicki–Fannes–Winter-type bounds $2g(\varepsilon)+\varepsilon\ln d$, which are not sharp in the linear term.
- **BLT Eq. (106)** is a conjecture with $h$ instead of $2h$, already refuted for $d\ge3$.
- **arXiv:2611.28749** gives purity-based estimates in restricted families only.
- **Y. Zhang (Zenodo)**: the search did not surface the record. Per prior attempts it gives a $d=3$ lower bound only.

**Conclusion.** I found no source with any $d\ge3$ upper bound whose linear coefficient is below $\log_2 d$. Nor did I find the exact coefficient $\log_2 C_d$ or the reduction to $\Pi=(\sum\tau)(1-\sum c^2)$. I believe the coefficient result is new.

**Caveat.** I could not access Sason's maximal-coupling entropy papers or the IEEE version of Zhang 2007 in this session. Both concern entropy, not MI, according to the Note's literature review.

## Recommendation

- **Full Paper upgrade.** It is worth pursuing, but not on the present content alone. As it stands, the attempt adds a Note-level result: the exact $\varepsilon$-coefficient $\log_2 C_d$ for all $d\ge3$, with an $O(\varepsilon^{3/2})$ remainder. Scores:

  | Axis | Score | Reason |
  |---|---|---|
  | Correctness | 5 | Pending the Lean gate. |
  | Novelty | 4 | |
  | Significance | 3 | A second-order coefficient, not a modulus. |

- **What would lift Significance to 4.** Either of the following:
  1. An exact modulus on an interval. The clean targets suggested by the numerics are:
     - $M_4(\varepsilon)=\min(2,2h(\varepsilon))$ for all $\varepsilon$, a strikingly simple closed form;
     - $M_3=2h-\varepsilon$ on $[0,1/3]$.

     The equal-mass flag of Claim 2 is tight at the block family, so the route is to keep $\Gamma$ exactly (not $\sum c^2$) and drop the threshold argument.
  2. Removal of the $\sqrt\varepsilon$ loss. That gives $C_d+O(\varepsilon)$ inside the log, which the attempt's own $\Pi'$-optimizer data supports.
- **Merge with the Note.** The Note already contains the attainment theorem. A combined "exact binary + $q$-ary second order" paper is the natural Full Paper.
- **Lean formalizations, in this order:**
  1. **Claim 2 key inequality.** State it in nats for $P=\mathrm{diag}(p)$, $Q$ on $[d]\times[d]$ and the decomposition $(c,a,B)$. It can go directly through `ProbDist`, entropy, and Gibbs/Jensen from `InfoTheory.Bridge`, without the identity as a separate lemma. This is the only real gap in the Lean gate.
  2. **End-to-end theorem.** Chain `mi_modulus_attained` / `mi_output_compression_fin` (BinaryMiExactModuliSupport), the key inequality, the bound $\Gamma\ge\sum c_i^2$, and `pi_bound_sqrt`. This gives $M_d(\varepsilon)\le$ the upper bound in bits.
  3. **Matching lower bound.** Restate `theorem2_block` (MutualInformationSharpContinuity) with the maximizing $k$, and add a finite lemma that $C_d$ is that maximum.
  4. **Optional.** The Claim 7 certificate violation is a one-variable real inequality. It is easy, but only needed if the paper states it as a proposition.

## Dead ends

None of my own: this is a review. The Pinsker completion of Claim 5 works, but it adds nothing beyond Claim 4.

## Verification

- **Scratch code.** The scripts are in my session scratchpad, not in the repo, as the brief requested. Their core is reproduced below; `h`, `H` and `MI` are in nats.

  ```python
  import numpy as np
  from scipy.optimize import minimize
  def xlogx(x): x=np.asarray(x,float); o=np.zeros_like(x); m=x>0; o[m]=x[m]*np.log(x[m]); return o
  H=lambda v:-xlogx(v).sum(); MI=lambda Q:H(Q.sum(1))+H(Q.sum(0))-H(Q.ravel())
  h=lambda e:-e*np.log(e)-(1-e)*np.log(1-e)
  Cd=lambda d:max((k-1)*(d-k)/k for k in range(2,d))
  def gap(x,d,eps):                      # P=diag(c+a), Q=diag(c)+B, TV<=eps automatically
      u,v,w=x[:d],x[d:2*d],x[2*d:].reshape(d,d)
      c=(1-eps)*u/u.sum(); a=eps*v/v.sum(); B=eps*w/w.sum()
      return H(c+a)-MI(np.diag(c)+B)
  def block_x(d,k,rng,noise):
      w=np.zeros((d,d)); w[:k,:k]=1-np.eye(k)
      return np.r_[np.ones(k),np.zeros(d-k),np.zeros(k),np.ones(d-k),w.ravel()]+noise*rng.random(2*d+d*d)
  def run(d,eps,starts,seed=1):
      rng=np.random.default_rng(seed); n=2*d+d*d; best=-1
      for s in range(starts):
          x0=block_x(d,rng.integers(2,d),rng,rng.choice([.01,.1,.5])) if s%2==0 else rng.random(n)**rng.choice([1,4,10])
          r=minimize(lambda x:-gap(x,d,eps),x0,method='L-BFGS-B',bounds=[(0,None)]*n,
                     options={'maxiter':8000,'ftol':1e-15,'gtol':1e-12})
          best=max(best,-r.fun)
      return best/np.log(2)   # bits; compare with (2*h(eps)+eps*np.log(Cd(d)))/np.log(2)
  ```

  The identity, key-inequality and upper-bound checks use seed 7 (compressed, 40,000 trials) and seed 11 (uncompressed $[d]\times[m]$, 60,000 trials).
- **Lean.** `lake env lean` and `leanchecker` were re-run on `QaryMiSecondOrder` (exit 0).
- **Not done.** I did not read or run `build.py`, and I did not touch the paper directory.

## References

- M. A. Alhejji, G. Smith, "A tight uniform continuity bound for equivocation," ISIT 2020; arXiv:1909.00787.
- M. Berta, P. Costa Rico, G. Kossmann, L. Lami, J. A. Zeiss, "Sharp continuity of quantum conditional entropy," arXiv:2607.24687v2.
- M. Berta, L. Lami, M. Tomamichel, IEEE T-IT 71(3) (2025); arXiv:2408.15226.
- M. E. Shirokov, Lett. Math. Phys. 113, 121 (2023).
- arXiv:2611.28749, "Sharp purity based entropy bounds and machine learning assisted entropy estimation" (abstract only).
- `paper/binary-mi-exact-moduli/main.tex` (Note: eq. (1), Lemma 1, Theorem 1, Lemma 2).
