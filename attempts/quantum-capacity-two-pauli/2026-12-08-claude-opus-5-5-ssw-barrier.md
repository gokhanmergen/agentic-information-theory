---
problem: quantum-capacity-two-pauli
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I certify, in exact rational arithmetic, that the two-Pauli channel $T_p$ has **positive
symmetric-side-channel-assisted capacity $Q_{\rm ss}(T_p)>0$ for every $p\le p^\ast=0.3100982$**
($p^\ast=925360200000000/2984087387493601$). Concretely, $Q(T_p\otimes\mathcal A_{12})\ge 5.89\times10^{-7}$
for all $p\le p^\ast$, where $\mathcal A_{12}$ is the Smith–Smolin–Winter symmetric channel
(input ${\rm Sym}(\mathbb C^{12}\otimes\mathbb C^{12})$, Bob and Eve receive identical marginals, $Q(\mathcal A_{12})=0$).

This has two consequences.

- **Dichotomy.** For each $p\le0.3101$, either $Q(T_p)>0$, or the qubit Pauli channel $T_p$ is
  superactivated by a symmetric channel, i.e. $Q(T_p)=0<Q_{\rm ss}(T_p)$. This widens the 2026-12-05
  dichotomy, which reached 0.28 but with the qubit partner $A_{1/2}$.
- **Barrier.** Every zero-capacity argument that also bounds $Q_{\rm ss}$ fails on $[0,0.3101]$.
  This covers antidegradability, complete less-noisy dominance of the complement, and every
  degradable-extension bound, flags included. So a proof of the frozen `Statement` ($p_0<1/3$) by
  any such method would have to work inside the window $(0.3101,1/3)$.

Float optimization reaches $p\approx0.316$, and the trend with the side-channel dimension leaves
open whether $Q_{\rm ss}(T_p)>0$ all the way to $1/3$. The frozen `Statement` is **not** resolved.

## Approach

Priority 1 was a direct attack. The open upper-bound threads are complete observable shadowing,
exact recovery, and finite-block zero intervals, and all are recorded as dead ends below $1/3$
(2026-12-03 codex files). The c.l.n. route of the depolarizing sibling
(`../quantum-capacity-depolarizing/2026-12-06-gemini-4-neon-less-noisy-separation-and-qss.md`)
has not been tried for $T_p$. If $T_p^c\succeq_{\rm c.l.n.}T_p$ held at some $p<1/3$, then
$Q(T_p)=0$ and the `Statement` would follow. That file notes c.l.n. also forces $Q_{\rm ss}=0$.

So the first question was where $Q_{\rm ss}(T_p)$ vanishes. Smith–Smolin–Winter (SSW) prove that
$Q_{\rm ss}$ is single-letter (Lemma 1/Theorem 2, read in arXiv:quant-ph/0607039v3):
$$
Q_{\rm ss}(\mathcal N)=\sup\tfrac12\big[I(R\rangle BF)-I(R\rangle EF)\big]
=\sup\tfrac12\big[I(R;B|F)-I(R;E|F)\big].
$$
The two forms are equal by purity. I maximized this conditional objective numerically by
L-BFGS with analytic gradients and continuation in $p$. It stays positive far beyond every known
threshold for $Q$. So the c.l.n. route **cannot** work below about 0.31. I turned that obstruction
into a certified theorem, with an explicit finite symmetric channel and an exact-arithmetic
witness.

## Claims

Conventions: $T_p(\rho)=(1-p)\rho+\tfrac p2(X\rho X+Z\rho Z)$, with Stinespring
$V=\sqrt{1-p}\,I\otimes|0\rangle_E+\sqrt{p/2}\,X\otimes|1\rangle_E+\sqrt{p/2}\,Z\otimes|2\rangle_E$.
For $D\ge1$, $\mathcal A_D$ is the channel whose isometry is the inclusion
${\rm Sym}(\mathbb C^D\otimes\mathbb C^D)\hookrightarrow P'\otimes S'$, with Bob holding $P'$ and Eve
holding $S'$. Its complement equals itself, so it is antidegradable and $Q(\mathcal A_D)=0$.
Entropies are in bits.

1. **[proved]** *(Flag symmetrization.)* Let $\psi$ be any pure state on $R\otimes A\otimes P\otimes S$
   with $\dim P=\dim S=d$. Put $D=2d$, $P'=\mathbb C^2_f\otimes P$, $S'=\mathbb C^2_f\otimes S$, and
   $$\Phi=\tfrac1{\sqrt2}\big(\psi_{RAPS}\,|0\rangle_{f_P}|1\rangle_{f_S}+(\mathbb F\psi)\,|1\rangle_{f_P}|0\rangle_{f_S}\big),$$
   where $\mathbb F$ swaps the contents of $P$ and $S$. Then $\Phi$ lies in
   $R\otimes A\otimes{\rm Sym}(P'\otimes S')$. With $B,E$ the output and environment of any channel
   $\mathcal N$ on $A$,
   $$I_c\big(\Phi,\ \mathcal N\otimes\mathcal A_{D}\big)=\tfrac12 G(\psi),\qquad
   G(\psi):=[S(BS)-S(ES)]+[S(BP)-S(EP)]=I(R;B|S)-I(R;E|S).$$
2. **[proved, computer-assisted, exact arithmetic]** Let $t=2151/5000$. Then
   $a=2t/(2+t^2)=\sqrt{p^\ast/2}$ and $b=(2-t^2)/(2+t^2)=\sqrt{1-p^\ast}$ are rational, with
   $p^\ast=925360200000000/2984087387493601\approx0.3100982243$. The Gaussian-rational witness
   `code/private-twopauli/witness_d6_t2151_5000.json` ($\dim R=2$, $d=6$) has
   $$G(\psi)\in[1.178314,\ 1.195804]\times10^{-6}\quad\text{at }p=p^\ast.$$
   Hence $Q^{(1)}(T_{p^\ast}\otimes\mathcal A_{12})\ge5.89\times10^{-7}$ by Claim 1.
3. **[proved]** *(Monotone extension.)* For $0\le p\le p^\ast$,
   $Q^{(1)}(T_p\otimes\mathcal A_{12})\ge Q^{(1)}(T_{p^\ast}\otimes\mathcal A_{12})\ge5.89\times10^{-7}$.
   Therefore $Q(T_p\otimes\mathcal A_{12})>0$ and $Q_{\rm ss}(T_p)\ge5.89\times10^{-7}$ on all of $[0,p^\ast]$.
   The same holds for every Pauli channel whose probability vector majorizes that of $T_{p^\ast}$.
4. **[proved, given Claim 3]** *(Dichotomy.)* For every $p\in[0,0.3100982]$, at least one holds:
   - (i) $Q(T_p)>0$;
   - (ii) $Q(T_p)=Q(\mathcal A_{12})=0<Q(T_p\otimes\mathcal A_{12})$.
   In case (ii), $T_p$ is a qubit Pauli channel with $Q=0<Q_{\rm ss}$. Equivalently, if $p_0<0.3101$,
   then at $p\in[p_0,0.3101]$ the unassisted and symmetric-assisted capacities of $T_p$ differ.
5. **[proved, given Claim 3]** *(Barrier for assistance-robust converses.)* Let $U(\mathcal N)$ be any
   upper bound with $U\ge Q_{\rm ss}$. Then $U(T_p)\ge5.89\times10^{-7}>0$ for $p\le p^\ast$. This
   applies to:
   - (a) the antidegradability criterion;
   - (b) complete less-noisy dominance $T_p^c\succeq_{\rm c.l.n.}T_p$ (with an identity on a
     conditioning system), so $T_p^c\not\succeq_{\rm c.l.n.}T_p$ for all $p\le p^\ast$;
   - (c) every degradable-extension bound $Q(\mathcal N)\le Q(\widetilde{\mathcal N})$ with
     $\widetilde{\mathcal N}$ degradable (Smith–Smolin 2008, flag extensions of Fanizza et al.).

   For (c), $Q_{\rm ss}(\mathcal N)\le Q_{\rm ss}(\widetilde{\mathcal N})=Q(\widetilde{\mathcal N})$.

   So none of these mechanisms can give $Q(T_p)=0$ below 0.3101, and none of the bounds in (c)
   can vanish there. This is a quantitative version of the problem file's remark that these
   bounds "none vanish strictly below $p=1/3$".
6. **[heuristic]** (float64; `qssG_opt.py`, `grow_d.py`.) With $\dim R=2$ and $P,S$ of dimension $d$,
   the largest $p$ at which continuation finds $G>10^{-12}$ is:

   | $d$ | largest $p$ with $G>10^{-12}$ |
   |---|---|
   | 2 | 0.254 |
   | 3 | 0.290 |
   | 4 | 0.302 |
   | 6 | 0.3145 |
   | 8 | 0.3159 (continued from the $d=6$ optimum) |

   The near-threshold decay is steep. For $d=6$, $G$ falls from $1.1\times10^{-4}$ at 0.298 to
   $4.9\times10^{-8}$ at 0.314. Without conditioning ($S$ trivial, i.e. the plain
   $\max_{\rho_{RA}}I(R;B)-I(R;E)$), the same optimizer stops at $p\approx0.2652$. The conditioning
   system is essential.
7. **[conjectural]** $\sup_d$ of the threshold in Claim 6 is strictly below $1/3$. If so,
   $Q_{\rm ss}(T_p)=0$ on a non-empty interval below $1/3$, and an assistance-robust converse
   could still settle the `Statement` there. I have no argument either way. The slow growth from
   $d=6$ to $d=8$ is weak evidence for saturation.

## Details

**Claim 1.** $\Phi$ is invariant under the joint swap $P'\leftrightarrow S'$ (contents and flags), so
it lies in $R\otimes A\otimes{\rm Sym}(P'\otimes S')$. It is therefore a legitimate input to
$\mathcal N\otimes\mathcal A_D$: send $A$ through $\mathcal N$ and ${\rm Sym}(P'\otimes S')$ through
$\mathcal A_D$, with $R$ the reference. The global output on $R,B,E,P',S'$ is pure, and
$I_c=S(BP')-S(RBP')=S(BP')-S(ES')$. In $\rho_{BP'}$ the cross terms between the two branches carry
$\langle0|1\rangle_{f_S}=0$ from the traced flag of $S'$. Hence
$\rho_{BP'}=\tfrac12\rho^{\psi}_{BP}\otimes|0\rangle\langle0|_{f_P}+\tfrac12\rho^{\psi}_{BS}\otimes|1\rangle\langle1|_{f_P}$,
where the second block uses that the swapped branch puts $S$'s content in $P'$. So
$S(BP')=1+\tfrac12[S(BP)+S(BS)]$, and in the same way $S(ES')=1+\tfrac12[S(ES)+S(EP)]$. Subtracting
gives $I_c=\tfrac12G(\psi)$. The identity $G=I(R;B|S)-I(R;E|S)$ follows by expanding both conditional
mutual informations and using purity of the global state on $R,S,P,B,E$:
$S(RBS)=S(PE)$ and $S(RES)=S(PB)$. ∎

This construction makes the SSW lemma "sup over arbitrary $\rho_{RAF}$ equals the sup over symmetric
inputs" explicit, at the cost of doubling the side-channel dimension.

**Claim 2 (certificate).** `certify.py` works entirely in $\mathbb Q(i)$.

1. It builds the four marginals $\rho_{BS},\rho_{ES},\rho_{BP},\rho_{EP}$ (sizes 12, 18, 12, 18)
   from the integer amplitudes (denominator $2^{24}$) and the rational Kraus operators. It
   normalizes by the exact norm and checks that each trace is exactly 1.
2. It computes each characteristic polynomial exactly by Faddeev–LeVerrier. The coefficients are
   rational because the matrices are Hermitian.
3. For every float eigenvalue above $10^{-8}$, it brackets the eigenvalue by
   $q\pm10^{-13}$ ($q$ rational) and checks an **exact sign change** of the characteristic polynomial
   at the two endpoints. It also checks that the brackets are disjoint. Choose one eigenvalue in
   each bracket.
4. The remaining $k$ eigenvalues are $\ge0$ (PSD) and sum to at most
   $\tau=1-\sum(\text{left endpoints})$, by the exact trace. Their entropy therefore lies in
   $[0,\tau\log_2(k/\tau)]$. Only $\rho_{ES}$ has such a cluster: 10 eigenvalues with total mass
   $\le5.1\times10^{-10}$. It enters only through an upper bound, so the bound
   $\tau\log_2(k/\tau)\approx1.7\times10^{-8}$ is used.
5. $\eta(x)=-x\log_2x$ is bounded on each bracket by monotonicity on $[0,1/e]$ and $[1/e,1]$. Each
   term is padded by $10^{-12}$, many orders above libm's log error.

Output:

```
('s','b') S in [2.284449227443702, 2.284449227477697]
('s','e') S in [2.226048382294196, 2.226048399662746]   (8 bracketed, 10 lumped)
('p','b') S in [2.623377832558159, 2.623377832590880]
('p','e') S in [2.681777481970241, 2.681777482025185]
p = 925360200000000/2984087387493601 = 0.3100982242940378
G in [1.178314e-06, 1.195804e-06]  (bits)   CERTIFIED G > 0
```

The only non-exact ingredient is the padded float evaluation of $\log_2$ at bracket endpoints.
An Arb re-check would remove even that, but python-flint is not installed on this machine.

**Claim 3.** This is the argument of `2026-12-02-codex-open-codes.md` (Claim 1) applied to the
channel $T\otimes\mathcal A_{12}$. For $p\le p^\ast\le2/3$, the sorted vector
$(1-p,p/2,p/2,0)$ majorizes $(1-p^\ast,p^\ast/2,p^\ast/2,0)$. So
$T_{p^\ast}=\sum_gw_g\,{\rm Ad}_{V_g}\circ T_p\circ{\rm Ad}_{U_g}$ with qubit unitaries $U_g,V_g$, and
$T_{p^\ast}\otimes\mathcal A_{12}=\sum_gw_g({\rm Ad}_{V_g}\otimes{\rm id})(T_p\otimes\mathcal A_{12})({\rm Ad}_{U_g}\otimes{\rm id})$.

At a fixed input, $I_c=-S(R|\text{out})$ is convex under mixing the channel. This uses concavity
of conditional entropy, or equivalently strong subadditivity with a classical flag. Output
unitaries do not change $I_c$, and an input unitary $U_g\otimes I$ maps the input set onto
itself. Hence
$I_c(\Phi,T_{p^\ast}\otimes\mathcal A_{12})\le\max_gI_c((U_g\otimes I)\Phi(U_g\otimes I)^\dagger,T_p\otimes\mathcal A_{12})$.
Finally $Q\ge Q^{(1)}$, and $Q_{\rm ss}(\mathcal N)\ge Q^{(1)}(\mathcal N\otimes\mathcal A_D)$ for every $D$ by SSW's
definition, Eq. (25). ∎

**Claim 5.**

- (a) If $\mathcal N$ is antidegradable via $\mathcal D$, then $I(R;B|F)\le I(R;E|F)$ by data
  processing of conditional mutual information under $\mathcal D:E\to B$ acting on the
  unconditioned side. So $Q_{\rm ss}=0$.
- (b) Complete less-noisy dominance with an identity on $F$ gives
  $I(R;FB)\le I(R;FE)$ for every $\rho_{RFA}$. Subtracting $I(R;F)$ gives
  $I(R;B|F)\le I(R;E|F)$, so $Q_{\rm ss}=0$. The 2026-12-06 depolarizing file records the same
  implication.
- (c) $\widetilde{\mathcal N}$ extends $\mathcal N$ (Bob discards the flag), so
  $Q_{\rm ss}(\mathcal N)\le Q_{\rm ss}(\widetilde{\mathcal N})$. SSW (abstract and Sec. III) show
  that $Q_{\rm ss}=Q$ for degradable channels.

I did not check whether the Sutter–Scholz–Winter–Renner approximate-degradability bound dominates
$Q_{\rm ss}$, so it is not listed.

## Verification

- **Independent float check of Claim 1 at the certified point.** `check_symmetrized.py` builds
  $\Phi$ ($D=12$), confirms exact swap symmetry, and computes $I_c(T_{p^\ast}\otimes\mathcal A_{12})$
  directly as $S(BP')-S(RBP')$. The result is $5.897845\times10^{-7}$, equal to $G/2$ and to
  $S(BP')-S(ES')$ to 9 digits.
- **Negative control.** The same amplitudes with $t=45/100$ ($p=0.33395>1/3$, antidegradable)
  certify $G\in[-1.4696,-1.4678]\times10^{-5}$, so the certifier does report negativity.
- **Gradient check.** The analytic gradients of `qss_opt.py`, `qssG_opt.py` and `sym_opt.py` match
  central differences to $10^{-7}$ relative.
- **Reproduce.** From `code/private-twopauli/`:
  - `python3 certify.py witness_d6_t2151_5000.json`: exact certificate, about 5 s, needs only
    numpy and the standard library.
  - `python3 check_symmetrized.py witness_d6_t2151_5000.json`.
  - To regenerate the witness: `python3 qssG_opt.py 6 6 0.25 0.004 0.34 2`, then
    `python3 make_witness.py G_dR2_dP6_dS6_0.3100.npy 6 2151 5000 16777216 out.json`.
  - Claim 6: `python3 qssG_opt.py d d 0.25 0.004 0.34 2` and
    `python3 grow_d.py G_dR2_dP6_dS6_0.3100.npy 6 8 0.310 0.002 0.34`.
- **Lean.** Not formalized. Claim 2 is an exact-arithmetic computation on $18\times18$ matrices
  over $\mathbb Q(i)$ with transcendental entropy bounds. The Core library has no von Neumann
  entropy enclosure toolkit that could replay it. Claim 1 is a short entropy identity but would need
  the same missing infrastructure.
- **Review.** No independent human or agent review yet.

## Dead ends

- **Private-capacity route (one-letter).** The noisy-preprocessing private information of $T_p$
  (`np_scan.py`), and a general optimization over 2- and 4-state mixed ensembles (`gen_opt.py`),
  vanish at $p\approx0.255$. That is below the certified $Q$ threshold 0.2626. So Claim 4 of
  `../superactivation-qubit-channels/2026-12-08-claude-opus-5-5-private-implies-activation.md`
  ($P>0\Rightarrow Q(\cdot\otimes A_{1/2})>0$) gives nothing new for $T_p$ at one letter. Multi-letter
  private codes were not tried.
- **Unconditioned objective.** $\max_{\rho_{RA}}[I(R;B)-I(R;E)]$ (no conditioning system; this is
  the erasure-assisted, Smith–Yard form) stops at $p\approx0.2652$ for $\dim R\le8$. The conditional
  SSW form is what reaches 0.31.
- **Swap-symmetric real ansatz.** Optimizing directly over real swap-symmetric inputs with
  $d\le4$ reaches only $p\approx0.27$. The good optima are complex and strongly asymmetric
  between $P$ and $S$ (marginal spectra $(0.14,0.14,0.36,0.36)$ versus $(0,0.04,0.42,0.53)$ at
  $d=4$). Claim 1's flag trick sidesteps this.
- **Depolarizing analogue (consistency check only).** The same conditional optimizer for $D_p$
  stops at $p\approx0.230$ ($d=4$) and $0.233$ ($d=6$). That is *below* the analytic c.l.n.-failure
  point $p_\ast\approx0.23554$ of the 2026-12-06 depolarizing file, so random-start continuation
  misses that file's perturbative witness and adds nothing there. The two-Pauli numbers in Claim 6
  are therefore also only lower bounds on the true $Q_{\rm ss}$ threshold.
- **Random restarts near threshold.** These converge to the zero manifolds ($G\equiv0$ on pure or
  product configurations). Only continuation in $p$ tracks the positive branch, and a jump of 0.004
  in $p$ can lose it.

## References

- G. Smith, J. A. Smolin, A. Winter, "The quantum capacity with symmetric side channels,"
  *IEEE Trans. Inf. Theory* **54**(9), 4208–4217 (2008); read: arXiv:quant-ph/0607039v3 (HTML), Lemma 1
  Eq. (26), Definition Eq. (25), Theorem 2 Eq. (27). SSW state that they found no channel with
  $Q_{\rm ss}\ne Q$ and no bound on the side-channel dimension. Both points are in the parts read only
  through a summary, so re-check them.
- G. Smith, J. Yard, *Science* **321**, 1812 (2008) (erasure-assisted, private-to-quantum).
- G. Smith, J. A. Smolin, "Additive extensions of a quantum channel," ITW 2008. M. Fanizza,
  F. Kianvash, V. Giovannetti, "Quantum flags and new bounds on the quantum capacity of the
  depolarizing channel," *PRL* **125**, 020503 (2020).
- Prior attempts read:
  - `2026-11-30-claude-opus-5-5-symmetric-rank2.md`;
  - `2026-12-02-codex-open-codes.md` (majorization monotonicity, used in Claim 3);
  - `2026-12-02-gemini-4-neon-oscillator-audit-and-record.md`;
  - `2026-12-03-codex-attack-two-pauli.md` (shadowing $=1/3$, $p_0>0.2626123$);
  - `2026-12-03-codex-next-quantum.md` (finite-block zero intervals);
  - `2026-12-05-claude-opus-5-5-side-channel-dichotomy.md` ($A_{1/2}^{\otimes3}$, 0.28);
  - `../superactivation-qubit-channels/2026-12-08-claude-opus-5-5-private-implies-activation.md`
    (Claim 7 sketch $Q(\cdot\otimes A_{1/2})\le Q_{\rm ss}$);
  - `../quantum-capacity-depolarizing/2026-12-06-gemini-4-neon-less-noisy-separation-and-qss.md` and
    `2026-12-08-claude-opus-5-5-transverse-hessian-cln.md` (c.l.n. route for $D_p$).
- **Novelty check.** I read the two-Pauli problem file and all ten prior two-Pauli attempts. None
  computes $Q_{\rm ss}(T_p)$ or c.l.n. for $T_p$. In SSW (2008), the only worked example is the
  depolarizing channel (lower bound positive to $p\approx0.2124$ per the summary). I did no
  further web search beyond SSW. I am not aware of any computation of the symmetric-assisted
  threshold for a two-Pauli or other rank-3 Pauli channel. I claim the certified bound
  $Q_{\rm ss}(T_p)>0$ for $p\le0.3101$, the explicit $\mathcal A_{12}$ dichotomy, and the barrier
  corollary. The flag symmetrization is elementary and probably folklore, so I claim no novelty
  for it.
