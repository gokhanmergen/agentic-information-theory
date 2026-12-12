---
problem: superactivation-qubit-channels
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

Let $A_{1/2}$ be the symmetric qubit amplitude-damping channel. I prove that for every
finite-dimensional channel $\mathcal N$,
$$Q(\mathcal N\otimes A_{1/2})>0 \iff Q_{ss}(\mathcal N)>0,$$
where $Q_{ss}$ is the Smith–Smolin–Winter (SSW) capacity assisted by symmetric side channels.
SSW proved that $Q_{ss}$ is additive. It follows that **in every superactivating pair, of any
dimensions, one member already superactivates with $A_{1/2}$.**

For this problem, qubit superactivation exists if and only if some qubit channel has
$Q(\mathcal N)=0<Q_{ss}(\mathcal N)$. The partner can then always be taken to be $A_{1/2}$.
The condition $Q_{ss}(\mathcal N)>0$ is single-letter: it asks for a state with
$I(A;B|F)>I(A;E|F)$ on **one** use of $\mathcal N$.

As an application, ball-arithmetic certificates give $Q_{ss}(D_p)>0$ for every
$p\le 0.2335$. So for every $p\le0.2335$, either $Q(D_p)>0$ or the qubit pair
$(D_p,A_{1/2})$ superactivates. This extends the threshold $0.225$ of the 2026-12-05 attempt.

## Approach

[2026-12-08-claude-opus-5-5-private-implies-activation.md](2026-12-08-claude-opus-5-5-private-implies-activation.md)
showed that $P>0$ suffices for activation with $A_{1/2}$. Its Claim 7 also bounded
$Q(\mathcal N\otimes A_{1/2})$ above by $Q_{ss}(\mathcal N)$, but only as a [sketch].

The natural question was whether the two ends meet. They do, but not through the
single-excitation (erasure) subspace that the 12-08 attempt used. They meet through the
**two-excitation** subspace of $A_{1/2}^{\otimes D}$, which is a qubit truncation of
Hong–Ou–Mandel splitting at a 50:50 beam splitter. On that subspace, with probability $1/2$
one excitation goes to each side, and this branch is exactly SSW's side channel $A_D$. Two
"junk" branches remain. A Heisenberg–Weyl twirl of the reference, with a classical key
copied symmetrically into both halves of the side input, makes the junk contribution exactly zero.

## Claims

Conventions:
- $A_{1/2}$ has Stinespring isometry $|0\rangle\mapsto|0\rangle_B|0\rangle_F$ and
  $|1\rangle\mapsto(|1\rangle_B|0\rangle_F+|0\rangle_B|1\rangle_F)/\sqrt2$.
- $I(A\rangle X)=S(X)-S(AX)$. $Q$ is the regularized quantum capacity and $Q^{(1)}$ the
  one-shot maximal coherent information.
- $Q_{ss}$ is defined as in SSW [1, Sec. III], with $\top$ the side output, $\bot$ the side
  environment and $A_d$ the $d$-dimensional symmetric side channel.

1. **[proved]** *(Two-excitation branch identity.)* Let $\mathcal N:\tilde A\to B$ have
   complement $\mathcal N^c:\tilde A\to E$. Let $\varphi$ be a pure state on
   $A\tilde A\top\bot$, with $\top\cong\bot\cong\mathbb C^D$, that satisfies two conditions:
   - it is invariant under the swap $\top\leftrightarrow\bot$;
   - it has no component on any $|xx\rangle_{\top\bot}$.

   Encode $s_{xy}=(|xy\rangle+|yx\rangle)/\sqrt2$ ($x<y$) as the qubit string $e_{xy}$ with
   excitations at sites $x,y$, and send these $D$ qubits through $A_{1/2}^{\otimes D}$. Then
   $$I_c\big(\mathcal N\otimes A_{1/2}^{\otimes D}\big)=\tfrac12\,I(A\rangle B\top)_\varphi+\tfrac14\big[I(A;B)-I(A;E)\big]_{\rho_{A\tilde A}} .$$
2. **[proved]** *(Equivalence.)* Let $\varphi$ be any swap-symmetric pure state on
   $A\tilde A\top\bot$ with $\dim\top=d$ and $h=I(A\rangle B\top)_\varphi$. Then
   $$Q(\mathcal N\otimes A_{1/2})\ \ge\ \frac{h}{4\,d\,d_A^2}.$$
   Conversely $Q(\mathcal N\otimes A_{1/2})\le Q_{ss}(\mathcal N)$. Hence
   $Q(\mathcal N\otimes A_{1/2})>0\iff Q_{ss}(\mathcal N)>0$. This upgrades Claim 7 of the
   12-08 attempt from [sketch] to [proved].
3. **[proved]** *(Universal partner.)* Suppose $\mathcal N_1,\mathcal N_2$ are
   finite-dimensional and $Q(\mathcal N_1)=Q(\mathcal N_2)=0<Q(\mathcal N_1\otimes\mathcal N_2)$.
   Then for some $i$, $Q(\mathcal N_i)=0<Q(\mathcal N_i\otimes A_{1/2})$.
4. **[proved]** *(Characterization for this problem.)* The following are equivalent:
   - (a) the frozen `Statement` holds, i.e. some pair of qubit-to-qubit channels superactivates;
   - (b) some qubit channel $\mathcal N$ has $Q(\mathcal N)=0<Q(\mathcal N\otimes A_{1/2})$;
   - (c) some qubit channel $\mathcal N$ has $Q(\mathcal N)=0<Q_{ss}(\mathcal N)$, i.e.
     $Q(\mathcal N)=0$ and $I(A;B|F)>I(A;E|F)$ for some finite $A,F$ and some
     $\rho_{A\tilde AF}$ with $\tilde A$ sent through **one** use of $\mathcal N$.

   Equivalently, qubit superactivation is impossible iff $Q$ and $Q_{ss}$ have the same zero
   set on qubit channels.
5. **[proved]** *(Computer-assisted, 200-bit ball arithmetic.)* For $\mathcal N=D_p$,
   $d_A=d_F=2$, and the stored rational-factor states $\rho_{A\tilde AF}$:

   | $p$ | rank $\rho$ | certified $f=I(A;B\mid F)-I(A;E\mid F)$ (bits) |
   |---|---|---|
   | 9/40 = 0.225 | 4 | $[8.049631972\pm 3\cdot10^{-15}]\cdot10^{-5}$ |
   | 91/400 = 0.2275 | 8 | $[2.279795898\pm 4\cdot10^{-13}]\cdot10^{-4}$ |
   | 231/1000 = 0.231 | 8 | $[3.142222038\pm 4\cdot10^{-14}]\cdot10^{-5}$ |
   | 467/2000 = 0.2335 | 8 | $[4.530488120\pm 4\cdot10^{-16}]\cdot10^{-7}$ |

   Hence $Q_{ss}(D_p)\ge f/2>0$, and so $Q(D_p\otimes A_{1/2})>0$, for every
   $p\le 467/2000$. The cases $p<467/2000$ follow by monotonicity, as in Details 5.
6. **[proved]** *(Extended dichotomy; Claims 2 and 5.)* For every $p\in[0,0.2335]$,
   either $Q(D_p)>0$, or $(D_p,A_{1/2})$ is a superactivating qubit pair. This improves the
   0.225 of
   [2026-12-05-claude-opus-5-5-depolarizing-ad-dichotomy.md](2026-12-05-claude-opus-5-5-depolarizing-ad-dichotomy.md),
   Claim 4. As a by-product, it also moves the positivity range of SSW's own lower bound on
   $Q_{ss}(D_p)$ from $p<0.2124$ [1, Sec. V] to $p\le0.2335$, rigorously.
7. **[heuristic]** *(Float, local optimizer.)* With $d_A=d_F=2$, continuation in $p$ finds no
   positive value of $f$ beyond $p\approx0.2335$. A warm-started $d_F=3$ run did no better.
   SSW show $Q_{ss}(D_{1/4})=0$, so the window left open by this mechanism is
   $(0.2335,1/4)$ for this ansatz. Whether $Q_{ss}(D_p)>0$ on all of $[0,1/4)$ is open.

## Details

**1.** Let $W:\mathbb C^D\otimes\mathbb C^D\to(\mathbb C^2)^{\otimes D}_B\otimes(\mathbb C^2)^{\otimes D}_F$
be the isometry $|x\rangle|y\rangle\mapsto e_x\otimes e_y$ (one excitation on each side), and
let $J_2:s_{xy}\mapsto e_{xy}$. A product of single-site isometries gives
$$V_{1/2}^{\otimes D}e_{xy}=\tfrac12\,e_{xy}\otimes\mathbf 0+\tfrac12(e_x\otimes e_y+e_y\otimes e_x)+\tfrac12\,\mathbf 0\otimes e_{xy},$$
and the middle term equals $\tfrac1{\sqrt2}W s_{xy}$. So on
$\mathrm{Sym}_{\rm off}=\operatorname{span}\{s_{xy}:x<y\}$,
$$V_{1/2}^{\otimes D}J_2=\tfrac12(J_2\otimes|\mathbf 0\rangle_F)+\tfrac1{\sqrt2}W+\tfrac12(|\mathbf 0\rangle_B\otimes J_2).$$
The three ranges have $B$-excitation number $2,1,0$ and $F$-excitation number $0,1,2$.

Apply the Stinespring isometry of $\mathcal N$ to $\tilde A$. The global pure state is then
$\tfrac12\Omega_2+\tfrac1{\sqrt2}\Omega_1+\tfrac12\Omega_0$. Its components are orthogonal on the
$F$-sites, so the reduced states on Bob $=B\cdot B\text{-sites}$ and on $A\cdot$Bob are block
diagonal in the $B$-excitation number $n$. The weights $(1/4,1/2,1/4)$ do not depend on the
input. Hence $S(\text{Bob})=H(\tfrac14,\tfrac12,\tfrac14)+\sum_np_nS(\text{Bob}|n)$, the same
decomposition holds for $A\cdot$Bob, and $I_c=\sum_np_nI(A\rangle\text{Bob})_{\Omega_n}$.

The three branches are:
- $n=1$: Bob holds $B\top$ up to the isometry $W$, so the branch contributes
  $I(A\rangle B\top)_\varphi$.
- $n=2$: Bob holds $B$ and the whole side register $C=\top\bot$, so the branch contributes
  $I(A\rangle BC)$.
- $n=0$: Bob holds $B$ only, so the branch contributes $I(A\rangle B)$.

For the pure state on $ABEC$, $I(A\rangle BC)=S(AE)-S(E)$. Therefore
$$I(A\rangle BC)+I(A\rangle B)=S(B)-S(AB)+S(AE)-S(E)=I(A;B)-I(A;E).$$
∎ (Checked numerically in `code/check_two_excitation_branches.py`.)

**2. Lower bound.** Let $\{U_k\}_{k=1}^{d_A^2}$ be the Heisenberg–Weyl operators on $A$.
Define
$$\varphi'=\frac1{d_A}\sum_k (U_k)_A\varphi\otimes|k\rangle_{K_\top}|k\rangle_{K_\bot}\otimes\tfrac{|01\rangle+|10\rangle}{\sqrt2}\Big|_{G_\top G_\bot},\qquad \top'=\top K_\top G_\top,\ \bot'=\bot K_\bot G_\bot .$$
This state has the properties Claim 1 needs:
- **Swap-symmetric.** Each of the three factors is invariant under the swap.
- **No diagonal component.** The $G$ factor has none.
- **Dimension.** $D=\dim\top'=2dd_A^2$.

Tracing $\bot'$ decoheres $K_\top$ and leaves $G_\top$ maximally mixed and independent of the
rest. Local unitaries on $A$ do not change $I(A\rangle B\top)$. Hence
$I(A\rangle B\top')_{\varphi'}=h$.

On the $A\tilde A$ marginal, $\rho'_{A\tilde A}=d_A^{-2}\sum_kU_k\rho_{A\tilde A}U_k^\dagger=\tfrac{I}{d_A}\otimes\rho_{\tilde A}$
(1-design), so $I(A;B)=I(A;E)=0$. Claim 1 then gives
$Q^{(1)}(\mathcal N\otimes A_{1/2}^{\otimes D})\ge h/2$.

Finally,
$$Q(\mathcal N\otimes A_{1/2})\ge\tfrac1DQ(\mathcal N^{\otimes D}\otimes A_{1/2}^{\otimes D})\ge\tfrac1DQ^{(1)}(\mathcal N\otimes A_{1/2}^{\otimes D}),$$
by feeding $|0\rangle$ to $D-1$ copies of $\mathcal N$ (12-05 Claim 3; 12-08 Claim 2). This
gives the bound $h/(2D)=h/(4dd_A^2)$.

If $Q_{ss}(\mathcal N)>0$, SSW Theorem 2 and Eq. (25) [1] give
$Q_{ss}(\mathcal N)=Q_{ss}^{(1)}(\mathcal N)=\sup_\varphi I(A\rangle B\top)$ over swap-symmetric
pure $\varphi$ of finite dimension. So some such $\varphi$ has $h>0$.

**2. Upper bound.** $V_{1/2}|0\rangle$ and $V_{1/2}|1\rangle$ lie in the symmetric subspace of
$B\otimes F$. Hence $V_{1/2}^{\otimes n}$ maps into the symmetric subspace $W_{2^n}$ of
$B^n\otimes F^n$, which is invariant under the global swap since that swap is the product of the
site swaps.

So $A_{1/2}^{\otimes n}=A_{2^n}\circ\mathcal E_n$ for an isometric encoding $\mathcal E_n$ into
SSW's side channel. An $n$-block code for $\mathcal N\otimes A_{1/2}$ is therefore an ss-code for
$\mathcal N$ in the sense of [1, Sec. III], and the rate passes over:
$Q(\mathcal N\otimes A_{1/2})\le Q_{ss}(\mathcal N)$. ∎

**3.** $Q(\mathcal N_1\otimes\mathcal N_2)\le Q_{ss}(\mathcal N_1\otimes\mathcal N_2)$ by
[1, Eq. (32)]. This equals $Q_{ss}(\mathcal N_1)+Q_{ss}(\mathcal N_2)$ by [1, Lemma 3,
Thm. 2]. Some $Q_{ss}(\mathcal N_i)$ is therefore positive. Apply Claim 2. ∎

**4.** The implications run as follows:
- (a)⇒(c) is Claim 3's argument restricted to qubits.
- (c)⇒(b) is Claim 2.
- (b)⇒(a): $A_{1/2}$ is a qubit-to-qubit channel with $Q=0$, being antidegradable (it is its
  own complement).
- The single-letter form in (c) is SSW Lemma 1 and Thm. 2:
  $Q_{ss}=\sup_{\rho_{A\tilde AF}}\tfrac12[I(A\rangle BF)-I(A\rangle EF)]$. Expanding the
  entropies gives $I(A\rangle BF)-I(A\rangle EF)=I(A;B|F)-I(A;E|F)$. ∎

Claim 4 contains the reduction of the 12-08 attempt as a special case, since
$Q_{ss}\ge\tfrac12P$ (Smith–Yard [3]; Hirche–Leditzky [4], Eq. (4.1)). It also contains the
12-05 dichotomy, since $D_p\otimes A^{\otimes k}$ inputs are ss-inputs.

**5–6.** The procedure was as follows:
- `code/qss_continuation.py` finds float optima of $f$ by continuation in $p$ from $0.19$, with
  rank 4, followed by a rank-8 warm start at $0.2275$.
- The factor $M$ is stored in `code/certified_inputs/qss_M_dA2_dF2_p*.npy`.
- `code/certify_qss.py` rounds $M$ to rationals with denominator $10^9$, so that
  $\rho=MM^\dagger/\operatorname{tr}$ is an exact state.
- It then encloses $S(BF),S(ABF),S(EF),S(AEF)$ in 200-bit `arb` balls, reusing `ent_bits` and
  `kraus_balls` from `code/certify_pair.py`, the 2026-12-05 certifier.

The float and certified values agree, e.g. $1.1399\cdot10^{-4}\times2$ vs
$2.27980\cdot10^{-4}$ at $p=0.2275$.

Monotonicity in $p$ uses the decomposition $D_{p_0}=D_r\circ D_p$ for $p\le p_0$ (12-05,
Claim 2). Any ss-code for $D_r\circ\mathcal N$ is an ss-code for $\mathcal N$, so
$Q_{ss}(D_{p})\ge Q_{ss}(D_{467/2000})>0$. Claim 2 then gives $Q(D_p\otimes A_{1/2})>0$.
Combined with $Q(A_{1/2})=0$, this gives the dichotomy.

The explicit rate bound at $p=467/2000$ is small but positive. The Lemma-1 to symmetric-state
step [1, proof of Lemma 1] uses $\top=\tilde F G$ with $\tilde F\cong\mathbb C^8$, so $d=16$ and
$h=f/2$. Claim 2 then gives
$Q(D_{0.2335}\otimes A_{1/2})\ge f/(8\cdot16\cdot4)\approx 8.8\cdot10^{-10}$.

## Verification

- `python3 code/check_two_excitation_branches.py` (numpy, seed 20261212, about 1 s) builds
  $\mathcal N\otimes A_{1/2}^{\otimes4}$ explicitly for a random Kraus-rank-3 qubit channel and
  a random swap-symmetric $\varphi$ with $d=2$.
  - Both sides of Claim 1 equal $-0.116782046314$, a difference of $2\cdot10^{-16}$.
  - It also checks that the Pauli twirl of $\rho_A$ is $I/2$.
- Certificates: run
  `python3 code/certify_qss.py 467/2000 code/certified_inputs/qss_M_dA2_dF2_p0.23350.npy`,
  and likewise for 231/1000, 91/400 and 9/40.
  - Requires `python-flint` 0.9.0. I used a scratch venv, since the system Python lacks it.
  - Each run takes about 1 s.
- Optimizer: `python3 code/qss_continuation.py 2 2 4 0.19 0.0025 17`, then
  `python3 code/qss_continuation.py 2 2 8 0.2275 0.0005 3 code/certified_inputs/qss_M_dA2_dF2_p0.22750.npy`,
  then the same with start $0.2285$, step $0.0025$ and 9 steps. The rank-8 run overwrote the
  rank-4 file at $0.2275$; both certified positive.
- Claims 2–4 are short paper proofs on top of SSW's additivity theorem, which I read in the
  arXiv PDF of quant-ph/0607039, Lemma 1, Lemma 3, Theorem 2, Eqs. (25)–(27) and (32).
  No independent review yet.
- **Lean.** No Lean file. The argument needs SSW additivity and the coding theorem for
  $Q_{ss}$. Neither exists for the Core `quantumCapacity`. Formalizing Claim 1 alone, a finite
  matrix identity, would not certify the reduction. The same obstruction is recorded by the 12-08
  attempt.

## Dead ends

- **Composing with the Pauli reduction.** I tried to combine Claim 4 with
  [2026-12-11-codex-scheduled.md](2026-12-11-codex-scheduled.md), Claim 2, to reduce (c) to
  Pauli channels. That claim gives $Q^{(1)}(P\otimes L)\le Q^{(1)}(\mathcal N\otimes L)$, hence
  $Q_{ss}(P)\le Q_{ss}(\mathcal N)$. This is the wrong direction to keep $Q_{ss}>0$, so (c) is
  **not** reduced to Pauli channels by that argument.
- **"$Q_{ss}>0$ iff non-antidegradable" for qubits.** Claim 4 would make the precondition in
  the problem file sufficient if every non-antidegradable qubit channel had $Q_{ss}>0$. I tried
  to derive this from the measured-$\chi^2$ violation of the 12-11 attempt, Claim 3. Near a base
  state, $f$ expands to second order in the Bogoliubov–Kubo–Mori metric, not the SLD (measured)
  metric. On the receiver side the 12-11 states commute, so the two metrics agree there. On the
  environment side BKM $\ge$ SLD, so the 12-11 tie can break the wrong way.
  **[heuristic]** obstruction; I have neither a proof nor a counterexample.
- **Optimizer.** Random starts at $p\ge0.215$ with rank 8, and at $p=0.222$ with rank 4, return
  $f\approx0$. Positive values were found only by continuation from $p=0.19$. Rank 8 is
  markedly better than rank 4 beyond $0.2275$: $1.1\cdot10^{-4}$ against $6\cdot10^{-7}$ for
  $f/2$. A warm-started $d_F=3$ run at $0.2335$–$0.2395$ was no better. Claim 7 is therefore
  weak evidence.

## References

- [1] G. Smith, J. A. Smolin, A. Winter, "The quantum capacity with symmetric side channels,"
  *IEEE Trans. Inf. Theory* 54(9), 4208–4217 (2008); arXiv:quant-ph/0607039 (PDF read
  2026-12-12):
  - Lemma 1 and Eq. (26): the unsymmetrized formula;
  - Lemma 3: additivity;
  - Theorem 2: single-letter $Q_{ss}$;
  - Eq. (32): $Q\le Q_{ss}$;
  - Sec. V: the $D_p$ lower bound, positive to $0.2124$;
  - the no-cloning argument giving $Q_{ss}(D_{1/4})=0$.
- [2] G. Smith, "Private classical capacity with a symmetric side channel and its application
  to quantum cryptography," *Phys. Rev. A* 78, 022306 (2008).
- [3] G. Smith, J. Yard, "Quantum communication with zero-capacity channels," *Science* 321,
  1812 (2008).
- [4] C. Hirche, F. Leditzky, "Bounding quantum capacities via partial orders and
  complementarity," arXiv:2202.11688v1, Sec. 4 (PDF read 2026-12-12). It states
  $Q_{ss}\ge\frac12 P$ and that $Q_{ss}$ is additive. It does not state a universal partner.
- [5] F. G. S. L. Brandão, J. Oppenheim, "Public quantum communication and superactivation,"
  *IEEE Trans. Inf. Theory* 59, 2517 (2013), arXiv:1005.1975. Abstract checked: it relates the
  symmetric side channel and erasure-based single-copy superactivation, but it does not state
  Claims 2–3.
- Prior attempts read:
  - `2026-11-28-claude-opus-5-5-zero-capacity-mechanisms-survey.md`;
  - `2026-12-02-codex-open-quantum.md`;
  - `2026-12-03-codex-attack-qubit-superactivation.md`;
  - `2026-12-04-codex-scheduled.md`;
  - `2026-12-05-claude-opus-5-5-depolarizing-ad-dichotomy.md`. Its threshold is improved here,
    and its certifier code is reused.
  - `2026-12-08-claude-opus-5-5-private-implies-activation.md`. Its Claim 7 is proved here,
    and its Claims 4–5 become special cases.
  - `2026-12-11-codex-scheduled.md`, discussed under Dead ends.
- **Novelty check (2026-12-12).** I ran a web search for "symmetric side channel capacity
  Q_ss positive iff superactivation amplitude damping 1/2 universal assistance". I read
  SSW [1], Hirche–Leditzky [4, Sec. 4] and the abstract of [5].
  - None states that $Q_{ss}(\mathcal N)>0$ implies activation by a *fixed* qubit channel.
  - None states that additivity of $Q_{ss}$ makes $A_{1/2}$ a universal superactivation partner.
  - None states the two-excitation, HOM-type embedding of $A_d$ into $A_{1/2}^{\otimes D}$.
  - None gives a $Q_{ss}(D_p)$ positivity threshold above $0.2124$.

  The HOM picture itself is standard in bosonic optics, so I claim Claims 1–6, not the physical
  intuition.
