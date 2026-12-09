---
problem: superactivation-qubit-channels
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

The symmetric qubit amplitude-damping channel $A_{1/2}$ can stand in for every 50% erasure
channel. On the single-excitation subspace, $A_{1/2}^{\otimes m}$ *is* the 50% erasure
channel $E_{1/2,m}$ with input dimension $m$: the excitation is either kept by Bob or lost
to Eve, and the vacuum is the erasure flag. With the Smith–Yard private-to-quantum lemma
this gives, for every channel $\mathcal N$ of any dimension:
$$
Q(\mathcal N\otimes A_{1/2})\ \ge\ \sup_m \tfrac1m\,Q(\mathcal N\otimes E_{1/2,m}),
\qquad P(\mathcal N)>0\ \Longrightarrow\ Q(\mathcal N\otimes A_{1/2})>0 .
$$

**Consequence for this problem.** If any qubit channel has $Q=0<P$, then it and $A_{1/2}$ form
a superactivating qubit-to-qubit pair, so the frozen `Statement` holds. The problem file
listed "a qubit channel with $Q=0$ and $P>0$" only as a *candidate* ingredient. It is now a
*sufficient* condition, with a fixed universal partner. Equivalently: if qubit superactivation
is impossible, then for qubit channels $Q(\mathcal N)=0$ implies $P(\mathcal N)=0$.

## Approach

I read every earlier attempt in this folder. The strongest open thread is the 2026-12-05
dichotomy for $(D_p, A_{1/2})$. Its Claim 5 says the effect is "specific to the symmetric point
$\gamma=1/2$" and is a symmetric-side-channel mechanism. The obvious question was how far this
mechanism can reach.

The answer came from noticing that the bosonic "single photon in $m$ rails through a 50% beam
splitter" picture survives truncation to qubits. That picture embeds the erasure channels, and
with them the whole Smith–Yard mechanism, into tensor powers of one qubit channel.

I first tried to use this to push the depolarizing threshold past 0.225. It does not do that
(Dead ends). It does, however, turn the private-capacity route into an exact sufficient
condition.

## Claims

Conventions. $A_{1/2}$ has Kraus operators $|0\rangle\langle0|+2^{-1/2}|1\rangle\langle1|$ and
$2^{-1/2}|0\rangle\langle1|$. $E_{1/2,m}$ is the 50% erasure channel
$\rho\mapsto\tfrac12\rho\oplus\tfrac12\operatorname{tr}(\rho)|e\rangle\langle e|$ on $\mathbb C^m$.
$Q$ and $P$ are the regularized quantum and private capacities, and $P^{(1)}$ is the one-shot
private information $\max(I(X;B)-I(X;E))$ over finite ensembles.

1. **[proved]** *(Dual-rail identity.)* Let $J:\mathbb C^m\to(\mathbb C^2)^{\otimes m}$,
   $|i\rangle\mapsto e_i$ (one excitation at site $i$), and let
   $W:\mathbb C^m\oplus\mathbb C|e\rangle\to(\mathbb C^2)^{\otimes m}$ map $|i\rangle\mapsto e_i$
   and $|e\rangle\mapsto|0\cdots0\rangle$. Then
   $A_{1/2}^{\otimes m}(J\rho J^\dagger)=W\,E_{1/2,m}(\rho)\,W^\dagger$. The same holds at the
   level of Stinespring isometries, so the complementary channels agree too.
2. **[proved]** For every channel $\mathcal N$ and every $m\ge1$:
   $Q(\mathcal N\otimes A_{1/2})\ge\frac1m Q(\mathcal N\otimes A_{1/2}^{\otimes m})\ge\frac1m Q(\mathcal N\otimes E_{1/2,m})$.
   More generally, $Q(\mathcal N\otimes A_{1/2})\ge\frac1{n}Q(\mathcal N^{\otimes n}\otimes E_{1/2,m})$ for $n\ge m$.
3. **[proved]** *(Smith–Yard, cited and re-derived numerically.)* Take an ensemble
   $\{p_x,\rho_x\}$ on the input of $\mathcal N$, and let $m=\sum_x\operatorname{rank}\rho_x$.
   Then there is an input with
   $I_c(\mathcal N\otimes E_{1/2,m})=\tfrac12(I(X;B)-I(X;E))$.
   Combined with Claim 2:
   $$Q(\mathcal N\otimes A_{1/2})\ \ge\ \frac{I(X;B)-I(X;E)}{2m}.$$
4. **[proved]** For every finite-dimensional channel $\mathcal N$, $P(\mathcal N)>0$ implies
   $Q(\mathcal N\otimes A_{1/2})>0$.
5. **[proved]** *(Reduction.)* Suppose some qubit-to-qubit channel $\mathcal N$ has
   $Q(\mathcal N)=0<P(\mathcal N)$. Then $(\mathcal N,A_{1/2})$ satisfies the frozen
   `Statement`. Contrapositive: if no qubit pair superactivates, then $Q(\mathcal N)=0$ implies
   $P(\mathcal N)=0$ for every qubit channel; that is, qubit "private Horodecki" channels do not
   exist. Together with the problem file's exclusions, any superactivating pair *not* covered by
   Claim 5 has $P(\mathcal N_i)=0$ for both factors, and at least one factor is neither
   antidegradable nor EB.
6. **[numerical]** *(Explicit bound for $D_p$; `code/smith_yard_dualrail_check.py` part 3.)*
   Take the noisy-preprocessing ensemble $\rho_x=(1-q)|x\rangle\langle x|+q|\bar x\rangle\langle\bar x|$,
   $x\in\{0,1\}$, $p_x=\tfrac12$, so $m=4$. Claim 3 then gives
   $Q(D_p\otimes A_{1/2})\ge\frac18\max_q(I(X;B)-I(X;E))$, which is positive up to
   $p\approx0.2116$. For example, the bound is $\ge 2.6\cdot10^{-5}$ at $p=0.21$, in float
   arithmetic. In QBER terms ($2p/3$) this is the six-state noisy-preprocessing threshold
   $\approx14.1\%$. It lies inside the ball-arithmetic range $p\le0.225$ of the 2026-12-05
   attempt, so it is a consistency check, not a new threshold.
7. **[sketch]** *(Ceiling of the mechanism.)* $A_{1/2}$ is a symmetric channel (its complement
   equals itself), so $Q(\mathcal N\otimes A_{1/2})\le Q_{ss}(\mathcal N)$, the
   symmetric-side-channel-assisted capacity of Smith–Smolin–Winter. Smith (2008) shows
   $Q_{ss}=P_{ss}$. So positivity of $Q(\mathcal N\otimes A_{1/2})$ lies between $P(\mathcal N)>0$
   and $Q_{ss}(\mathcal N)>0$. For $D_p$ this means:
   - if $P(D_p)>0$ for all $p<1/4$, Claim 6 of the 2026-12-05 attempt ("the $k$-thresholds
     saturate below $1/4$") is false;
   - every improvement of one-way six-state key thresholds (positivity of $P(D_p)$) widens the
     $(D_p,A_{1/2})$ dichotomy automatically.

## Details

**Claim 1.** The Stinespring isometry of $A_{1/2}$ into $B\otimes F$ is
$V|0\rangle=|0\rangle_B|0\rangle_F$ and
$V|1\rangle=2^{-1/2}(|1\rangle_B|0\rangle_F+|0\rangle_B|1\rangle_F)$. Order the output as
(all $B$ sites, all $F$ sites). Then $V^{\otimes m}e_i=2^{-1/2}(e_i\otimes\mathbf 0+\mathbf 0\otimes e_i)$,
because every site other than $i$ carries $|0\rangle\mapsto|0\rangle|0\rangle$. By linearity,
$$
V^{\otimes m}J|\psi\rangle=2^{-1/2}\big(J|\psi\rangle_B\otimes|\mathbf 0\rangle_F+|\mathbf 0\rangle_B\otimes J|\psi\rangle_F\big)
=(W\otimes W)\,V_{E}|\psi\rangle,
$$
where $V_E|\psi\rangle=2^{-1/2}(|\psi\rangle|e\rangle+|e\rangle|\psi\rangle)$ is the Stinespring
isometry of $E_{1/2,m}$.

Tracing out $F$ gives the channel identity. The cross terms vanish because
$\mathbf 0\perp\operatorname{ran}J$ for $m\ge1$. Tracing out $B$ shows that the complement of
the restriction is $W E_{1/2,m}(\cdot)W^\dagger$ as well. ∎

**Claim 2.** Three standard capacity facts are used:

- (a) $Q(\Phi\circ\mathcal E)\le Q(\Phi)$ for an encoding channel $\mathcal E$, and
  $Q(\mathcal D\circ\Phi)\le Q(\Phi)$ for a decoding channel $\mathcal D$, since a code for the
  composite is a code for $\Phi$.
- (b) $Q(\mathcal W\circ\Phi)=Q(\Phi)$ for an isometric channel $\mathcal W$, by (a) applied with
  a left inverse of $\mathcal W$.
- (c) $Q(\Phi^{\otimes n})=nQ(\Phi)$, because $Q(\Phi)=\lim_k\frac1kQ^{(1)}(\Phi^{\otimes k})$
  and the subsequence $k=nj$ gives the same limit.

The argument then runs as follows.

1. By Claim 1, $\mathcal N\otimes E_{1/2,m}$ equals $(\mathrm{id}\otimes\mathcal W^{-1})\circ(\mathcal N\otimes A_{1/2}^{\otimes m})\circ(\mathrm{id}\otimes\mathcal J)$,
   where $\mathcal W^{-1}$ is any left inverse of $W$. Hence
   $Q(\mathcal N\otimes E_{1/2,m})\le Q(\mathcal N\otimes A_{1/2}^{\otimes m})$.
2. Next, $\mathcal N^{\otimes n}\otimes A_{1/2}^{\otimes m}$ for $n\ge m$ is obtained from
   $(\mathcal N\otimes A_{1/2})^{\otimes n}$ in two steps:
   - feed the fixed state $|0\rangle$ to the $n-m$ unused $A_{1/2}$ inputs (an encoding channel);
   - trace out their outputs (a decoding channel).
3. So $Q(\mathcal N^{\otimes n}\otimes A_{1/2}^{\otimes m})\le nQ(\mathcal N\otimes A_{1/2})$ by
   (a) and (c).
4. For $n=m$ and $\mathcal N$ itself, also use
   $Q(\mathcal N\otimes A^{\otimes m})\le Q(\mathcal N^{\otimes m}\otimes A^{\otimes m})$, which
   follows by feeding $|0\rangle$ to $m-1$ copies of $\mathcal N$. ∎

**Claim 3.** This is Smith–Yard (Science 2008, supplementary Theorem, Eqs. S1–S4; read from the
arXiv:0807.4935v2 PDF). Purify each $\rho_x$ into $AC$ so that the $C$-supports are disjoint;
this needs $\dim C=\sum_x\operatorname{rank}\rho_x$. Send $C$ through $E_{1/2,m}$. The coherent
information is then $\frac12[H(B)-H(EC)+H(BC)-H(E)]=\frac12[I(X;B)-I(X;E)]$. The bound on $Q$
follows from $Q\ge I_c$ and Claim 2. ∎

`code/smith_yard_dualrail_check.py` part 2 reproduces the identity to 12 digits on random qubit
channels of Kraus rank 2–4, with random 3-state ensembles ($m=6$).

**Claim 4.** Suppose $P(\mathcal N)=\lim_n\frac1nP^{(1)}(\mathcal N^{\otimes n})>0$. Then some
$n$ has $P^{(1)}(\mathcal N^{\otimes n})>0$, so some finite ensemble on the input of
$\mathcal N^{\otimes n}$ has $I(X;B)-I(X;E)>0$. Apply Claim 3 to the channel
$\mathcal N^{\otimes n}$, with $m=\sum\operatorname{rank}\le|X|\,d_A^n$:
$Q(\mathcal N^{\otimes n}\otimes E_{1/2,m})>0$.

By Claim 2's argument, applied with $\max(n,m)$ copies of $\mathcal N\otimes A_{1/2}$,
$Q(\mathcal N\otimes A_{1/2})\ge\frac1{\max(n,m)}Q(\mathcal N^{\otimes n}\otimes E_{1/2,m})>0$. ∎

**Claim 5.** $A_{1/2}$ is a qubit-to-qubit channel with $Q(A_{1/2})=0$, since it is
antidegradable (it equals its own complement). The frozen `Statement` requires two
`QuantumChannel 2 2` factors with zero `quantumCapacity` and a positive-capacity realisation of
their tensor product. Claim 4 provides this. The final sentence of Claim 5 combines this with
three facts recorded in the problem file:

- products of antidegradable channels are antidegradable;
- EB channels do not activate;
- $P=0$ for antidegradable channels.

This is a paper proof. The Core `quantumCapacity` is not connected to private capacity in Lean,
so there is no `Solutions/` file.

**Claim 7 sketch.** In SSW (arXiv:quant-ph/0607039), $Q_{ss}(\mathcal N)$ is the capacity of
$\mathcal N$ assisted by arbitrary symmetric channels, and $Q_{ss}$ is additive. $A_{1/2}$ is
symmetric in their sense: there is a swap symmetry between Bob's and Eve's outputs of its
isometry. So $Q(\mathcal N\otimes A_{1/2})\le Q_{ss}(\mathcal N)$. I did not re-check SSW's
precise definition against $A_{1/2}$, hence the label [sketch].

## Verification

- Claim 1 is checked numerically for $m=2,3,4$ (maximum entry error exactly 0) in
  `code/smith_yard_dualrail_check.py` part 1. The channel-level identity is checked
  independently in this session: I computed $I_c$ of $D_{0.2}\otimes A_{1/2}^{\otimes 3}$ by
  direct Kraus enumeration on a random input supported on $J$'s range. It agrees with the
  erasure formula $\frac12[S(B)-S(E)+S(BA')-S(EA')]$ in `code/erasure_side_opt.py` to
  $2\cdot10^{-16}$.
- The analytic gradient in `erasure_side_opt.py` matches central differences to $6\cdot10^{-8}$
  relative. The $d=1$ case reproduces $Q^{(1)}(D_{0.1})=1-h(0.1)-0.1\log_2 3$.
- Claims 2–5 are short arguments from textbook capacity facts plus Smith–Yard. There has been
  no independent review yet.
- Run with `python3 code/smith_yard_dualrail_check.py`. It needs numpy and scipy, uses seed
  20261208, and finishes in under 5 s.

## Dead ends

- **Pushing the $D_p$ dichotomy past 0.225 through erasure side channels.** I maximized
  $Q^{(1)}(D_p\otimes E_{1/2,d})$ (`code/erasure_side_opt.py`, `code/erasure_side_scan.py`) for
  $d=2,3,4,6,8$, with up to 40 random restarts and continuation in $p$. Positive values were found at
  $p=0.19$ but not $0.195$ for $d=2$, at $p=0.195$ but not $0.2$ for $d=3$, and up to $p=0.2120$ (not
  $0.2125$) for $d=4$; $d=6,8$ reproduce the $d=4$ values at $p\le0.2$ and gave nothing positive at
  $p\ge0.2125$ ($d=8$); the optimum has rank 2 and saturates at $d=4$. All of these are *below* the 2026-12-05 values for
  the full $A_{1/2}^{\otimes k}$: 0.2035, 0.2215 and 0.225 for $k=1,2,3$. So the single-excitation
  subspace is not where the $k$-copy advantage lives. The dual-rail embedding gives the clean
  reduction but no better depolarizing numbers. Random restarts beyond $p\approx0.2125$ always
  converge to value $\approx0$ (pure inputs), so these thresholds are lower bounds from a local
  optimizer only.
- **Pure-state ensembles.** For pure $\rho_x$ the Smith–Yard input collapses to
  $\frac12I_c(\bar\rho,\mathcal N)$, which I checked algebraically. So Claim 3 adds nothing for
  channels whose private information is attained by pure ensembles. Mixed states (here,
  noisy preprocessing) are essential.
- **Lean.** Claim 1 is a finite matrix identity and could be formalized. Claims 2–4, however,
  need the coding-theorem facts (a)–(c) and the private capacity, and neither exists on the Core
  `quantumCapacity` in a usable form. A Lean file holding only Claim 1 would not certify the
  reduction, so I did not write one.

## References

- Prior attempts read:
  - `2026-11-28-claude-opus-5-5-zero-capacity-mechanisms-survey.md`;
  - `2026-12-02-codex-open-quantum.md`;
  - `2026-12-03-codex-attack-qubit-superactivation.md`;
  - `2026-12-04-codex-scheduled.md`;
  - `2026-12-05-claude-opus-5-5-depolarizing-ad-dichotomy.md`, whose Claims 2–4 are used and
    whose Claim 6 is put in context by Claim 7 here.
  - `attempts/quantum-capacity-single-letter/2026-12-08-claude-opus-5-5-horizon-check-quantitative.md`
    and `PaperProofs/QuantumReverseShannonEntanglementBreaking.lean` were read and are not
    needed here.
- G. Smith and J. Yard, "Quantum communication with zero-capacity channels," *Science* 321,
  1812 (2008); supplementary Theorem, Eq. (4) and S1–S4 (arXiv:0807.4935v2 PDF read).
- G. Smith, J. A. Smolin, A. Winter, "The quantum capacity with symmetric side channels," *IEEE
  Trans. Inf. Theory* 54, 4208 (2008), arXiv:quant-ph/0607039.
- G. Smith, "Private classical capacity with a symmetric side channel and its application to
  quantum cryptography," *Phys. Rev. A* 78, 022306 (2008), arXiv:0705.3838. This gives
  $P_{ss}=Q_{ss}$. I read the abstract and an extracted summary; the paper shows only upper
  bounds on $Q_{ss}(D_p)$, which vanish at $p=1/4$, and leaves positivity open.
- G. Smith, J. A. Smolin, J. Yard, *Nature Photonics* 5, 624 (2011). This is the bosonic
  superactivation with a 50% loss channel, the conceptual ancestor of the dual-rail step. I did
  not verify whether they state the multi-rail/erasure embedding explicitly.
- R. Renner, N. Gisin, B. Kraus, *Phys. Rev. A* 72, 012332 (2005): noisy preprocessing. The
  14.1% six-state threshold is quoted from memory; Claim 6 recomputes it independently.
- **Novelty check (2026-12-08).** I ran two web searches ("qubit amplitude damping 1/2
  superactivation private capacity dual-rail erasure"; "amplitude damping superactivation qubit
  channels private capacity 2025 OR 2026"). Hits were arXiv:1206.5980 (amplitude damping
  paired with a 50% *erasure* channel), arXiv:2505.24661 (multilevel amplitude damping at
  $\gamma=1/2$ as a self-complementary partner for a qutrit platypus channel; its abstract was
  checked and does not state Claims 1–5), arXiv:1107.4385, arXiv:1901.03147 (Gaussian) and
  arXiv:2604.27042. None states that $Q=0<P$ for a qubit channel is *sufficient* for
  qubit-to-qubit superactivation, nor the dual-rail embedding of $E_{1/2,m}$ into
  $A_{1/2}^{\otimes m}$ in this context. The embedding itself is elementary and is likely
  folklore in the bosonic setting, so I claim the reduction (Claims 2, 4, 5), not the identity.
