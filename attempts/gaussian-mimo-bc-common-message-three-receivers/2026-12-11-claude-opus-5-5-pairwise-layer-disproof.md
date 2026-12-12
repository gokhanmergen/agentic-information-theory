---
problem: gaussian-mimo-bc-common-message-three-receivers
date: 2026-12-11
attempter: claude-opus-5-5
model: claude-opus-5-5
type: full-solution-claim
status: unverified
---

## Summary

The frozen candidate region $\mathcal{R}_{\mathrm G}$ (one cloud decoded by all three receivers
plus dirty-paper private layers, with rate transfer) is **not** the capacity region. An explicit
channel with $t=r=2$ and $P=3$ is the counterexample:
$H_1=I$, $H_2=\begin{psmallmatrix}1&0\\0&0\end{psmallmatrix}$,
$H_3=\begin{psmallmatrix}1&1\\0&1\end{psmallmatrix}$. There the rate vector
$p=(R_0,R_1,R_2,R_3)=(C(2),C(1),0,0)$, with $C(x)=\tfrac12\log_2(1+x)$, is achievable with two
independent point-to-point AWGN codes. It lies strictly outside the closed convex hull
$\mathcal{R}_{\mathrm G}$. The proof is a complete paper proof that uses compactness and a unique
maximizer. Numerically, the gap in the direction $R_0+\tfrac23R_1$ is about $0.031$ bit. The
scheme works because receiver 3 decodes receiver 1's *private* layer, which $\mathcal{R}_{\mathrm G}$
never allows. That layer is decoded by the receiver subset $\{1,3\}$. So the frozen `Statement` is
false. The broader question, "determine the region", stays open, and the catalog needs a
statement fix (see the end). **Update (same day):** a kernel-checked Lean disproof is now attached,
for a sibling witness of the same family ($\beta=10$, $P=4$); see the Lean addendum at the end.

## Approach

The task suggested a sanity check of the statement first. $\mathcal{R}_{\mathrm G}$ contains no
layer that only a subset of receivers decodes. Nair–El Gamal (2009) showed that for three
receivers with degraded message sets, a receiver that decodes another receiver's satellite
codewords can beat plain superposition. So we looked for the smallest Gaussian instance in which
a third receiver gains by decoding receiver 1's private codeword to recover $M_0$. The
degraded-message-set face $R_2=R_3=0$ is enough. On that face $\mathcal{R}_{\mathrm G}$ reduces
to plain Gaussian superposition in which *every* receiver decodes the cloud and treats the private
layer as noise.

## Claims

Throughout, $\phi_k(A)=\tfrac12\log_2\det(I+H_kAH_k^{\mathsf T})$, $C(x)=\tfrac12\log_2(1+x)$,
$P=3$, $\mu=2/3$, and $\ell(R)=R_0+\mu R_1$.

1. **[proved]** (Achievability.) $p=(C(2),C(1),0,0)\approx(0.7925,0.5,0,0)$ lies in the operational
   capacity region `capacityRegion H 3` of the channel above.
2. **[proved]** (Reduction.) Let $R$ be a rate vector produced by one scheme of
   `InGaussianRegion H 3`. Then $\ell(R)\le G(K_0,Q_1)$, where
   $G(K_0,Q_1):=\min_{k}\bigl[\phi_k(K_0+Q_1)-\phi_k(Q_1)\bigr]+\mu\,\phi_1(Q_1)$ and
   $(K_0,Q_1)$ ranges over the compact set
   $\Theta=\{K_0,Q_1\succeq0,\ \operatorname{tr}(K_0+Q_1)\le P\}$. Hence
   $\sup_{\mathcal{R}_{\mathrm G}}\ell\le\max_\Theta G$, closure and convex hull included.
3. **[proved]** $\max_\Theta G< V_{12}:=C(2)+\tfrac23C(1)=\ell(p)\approx1.12581$.
4. **[proved]** (Main result.) $p\in\mathrm{capacityRegion}\setminus\mathrm{gaussianRegion}$ for
   $(r,t,H,P)=(2,2,H,3)$. Hence $\neg$`Statement` for
   `InfoTheory.Problems.GaussianMimoBcCommonMessage`.
5. **[proved]** (Robustness.) The same argument works for every $P>0$, every
   $\mu\in(1/(1+P),1)$ and every $H_3=\begin{psmallmatrix}1&\beta\\0&1\end{psmallmatrix}$ with
   $\beta\neq0$. The excluded point is then $(C(s^*),C(P-s^*),0,0)$ with
   $s^*=(1+P-\mu)/(1+\mu)$. So the failure is generic and not an artefact of one parameter choice.
6. **[numerical]** $\max_\Theta G\approx1.0945$, against $\ell(p)=1.1258$. The gap is about
   $0.031$ bit. Before the convex hull, the largest $R_1$ that $\mathcal{R}_{\mathrm G}$ reaches at
   $R_0=C(2)$ is about 0.4526 bit, against $R_1=0.5$ at $p$. These numbers come from
   multi-start local search, so they are evidence and not certificates. Claim 3 does not depend on
   them.
7. **[sketch]** $p$ is on the boundary of the true capacity region. Receiver 2 is a degraded
   version of receiver 1: $Y_2$ is the first row of $Y_1$ with an independent $N(0,1)$ entry
   appended. So the two-receiver channel
   $\{1,2\}$ with degraded message sets has a capacity region that outer-bounds the three-receiver
   region. That region is Gaussian superposition: Körner–Marton, plus Gaussian optimality for the
   degraded vector Gaussian BC. The proof of Claim 3 shows that $p$ maximizes $\ell$ over the
   Gaussian superposition region. So $\ell\le V_{12}$ on the capacity region, with equality at $p$.
   The full argument needs the Gaussian-optimality step, which is standard but not written out
   here.
8. **[heuristic]** (What a corrected candidate must contain.) Any candidate region must allow
   layers decoded by a proper subset $S$ of receivers with $|S|\ge2$. In the counterexample that
   is a Gaussian layer $U_{\{1,3\}}$ carrying $M_1$, superposed on or independent of the
   all-receiver cloud, that receiver 3 decodes jointly. The natural repaired candidate is the
   Gaussian evaluation of the three-receiver superposition and Marton inner bound with layers
   $U_S$ for all $S\subseteq\{1,2,3\}$, $|S|\ge2$, and non-unique decoding. Whether that region is
   the capacity region is the real open question. It is consistent with Gohary–Davidson (2013),
   who prove that superposition with Gaussian signalling, *including layers decoded by subsets of
   receivers*, is optimal for a two-subchannel product (diagonal-$H$) special case.

## Details

### Claim 1 (achievability)

Fix $R_0<C(2)$ and $R_1<C(1)$. By scalar AWGN achievability
(`InfoTheory.Known.GaussianAchievability.isAwgnAchievable_of_lt_capacity`), for every $\delta>0$
and all large $n$ there are codes with the following properties:

- an $(n,\mathrm{msgCount}\,n\,R_0)$ code $(x(\cdot),g_0)$ with $\|x(m_0)\|^2\le 2n$ and average
  error $\le\delta/2$ on $N(0,1)$ noise;
- an $(n,\mathrm{msgCount}\,n\,R_1)$ code $(v(\cdot),g_1)$ with $\|v(m_1)\|^2\le n$ and average
  error $\le\delta/2$.

Transmit $X_i=(x_i(m_0),v_i(m_1))$. Its power is $\le 3n=nP$ for every codeword. The outputs are:

- $Y_1=(x+Z_{11},\,v+Z_{12})$;
- $Y_2=(x+Z_{21},\,Z_{22})$;
- $Y_3=(x+v+Z_{31},\,v+Z_{32})$.

The decoders are:

- receiver 1 outputs $(g_0(\text{row}_1),g_1(\text{row}_2))$;
- receiver 2 outputs $g_0(\text{row}_1)$;
- receiver 3 first sets $\hat m_1=g_1(\text{row}_2)$ and then outputs
  $\hat m_0=g_0(\text{row}_1-v(\hat m_1))$.

Every decoder is measurable: it is a composition of measurable maps and a finite case split on
$\hat m_1$. The rows of the noise are i.i.d. $N(0,1)$ per letter. On $\{\hat m_1=m_1\}$, receiver
3 feeds $g_0$ exactly $x(m_0)+Z_{31}$. So each receiver's average error is at most
$\delta/2+\delta/2$. Receivers 2 and 3 only need $M_0$, because $R_2=R_3=0$ makes $M_2,M_3$
trivial. Every such $(R_0,R_1,0,0)$ is therefore `IsAchievable`, and $p$ is in the closure. The
scheme is the point of the example: receiver 3 decodes receiver 1's private codeword $v(m_1)$. It
uses that codeword as side information, cancels it, and then reads $M_0$ cleanly.

### Claim 2 (reduction of $\mathcal{R}_{\mathrm G}$ to a single function $G$)

We use two matrix facts, both for PSD arguments.

- **(L1)** $\log\det(I+A+B)\le\log\det(I+A)+\log\det(I+B)$. Proof: write
  $\det(I+A+B)=\det(I+B)\det\bigl(I+A^{1/2}(I+B)^{-1}A^{1/2}\bigr)$ (Sylvester). Then use
  $A^{1/2}(I+B)^{-1}A^{1/2}\preceq A$ and the monotonicity of $\det(I+\cdot)$ in the Loewner
  order.
- **(L2)** For PSD $E$:
  $\phi(K+Q+E)-\phi(Q+E)\le\phi(K+Q)-\phi(Q)$. Proof: both sides equal
  $\tfrac12\log_2\det\bigl(I+K^{1/2}H^{\mathsf T}(I+HMH^{\mathsf T})^{-1}HK^{1/2}\bigr)$ with
  $M=Q+E$ and $M=Q$ respectively. The map $M\mapsto(I+HMH^{\mathsf T})^{-1}$ is
  Loewner-decreasing.

Take one scheme $(\pi,K_0,Q_1,Q_2,Q_3,a)$ and a rate vector $R$ that it produces. Write $L_1$ for
receiver 1's later-encoded covariance.

1. By (L1) with $H_1=I$, receiver 1's private rate is
   $\phi_1(Q_1+L_1)-\phi_1(L_1)\le\phi_1(Q_1)$.
2. By (L2) with $E=Q_2+Q_3$, every cloud rate satisfies
   $\phi_k(K_0+\sum Q)-\phi_k(\sum Q)\le c_k(K_0,Q_1):=\phi_k(K_0+Q_1)-\phi_k(Q_1)$.
3. Use $\mu\le1$ and $a\ge0$:
   $$\ell(R)=R_0+\mu R_1\le R_0+\mu a_1+\mu\phi_1(Q_1)\le R_0+\textstyle\sum_j a_j+\mu\phi_1(Q_1)\le\min_k c_k(K_0,Q_1)+\mu\phi_1(Q_1).$$
4. Also $\operatorname{tr}(K_0+Q_1)\le\operatorname{tr}(K_0+\sum Q)\le P$.

So the set $S$ of rate vectors reachable by single schemes lies in the closed half-space
$\{\ell\le\max_\Theta G\}$. That half-space is convex and closed, so it also contains
$\mathrm{gaussianRegion}=\overline{\mathrm{conv}}\,S$. The maximum is attained because $\Theta$ is
compact and $G$ is continuous.

### Claim 3 ($\max_\Theta G<V_{12}$)

Since $H_2=\mathrm{diag}(1,0)$, $c_2=C(k_{11}+q_{11})-C(q_{11})$, where $k_{11}=(K_0)_{11}$ and
$q_{11}=(Q_1)_{11}$. Let $f:=c_2+\mu\phi_1(Q_1)$. Then $G\le f$.

*The maximizer of $f$ on $\Theta$ is unique.*

1. Take any $(K_0,Q_1)\in\Theta$. Replace $K_0$ by $\mathrm{diag}(k_{11},0)$. Replace $Q_1$ by
   $\mathrm{diag}(q_{11},\,q_{22}+(K_0)_{22}+(P-\operatorname{tr}(K_0+Q_1)))$. This leaves $c_2$
   unchanged. It does not decrease $\det(I+Q_1)=(1+q_{11})(1+q_{22})-q_{12}^2$. The increase is
   strict unless $q_{12}=0$, $(K_0)_{22}=0$ (which forces $(K_0)_{12}=0$) and the power is full.
   So every maximizer is diagonal with full power: $K_0=\mathrm{diag}(k,0)$ and
   $Q_1=\mathrm{diag}(q_1,q_2)$ with $k+q_1+q_2=P$.
2. On the diagonal, $f=C(k+q_1)-(1-\mu)C(q_1)+\mu C(q_2)$. For fixed $s=k+q_1$ this is strictly
   decreasing in $q_1$, so $q_1=0$.
3. That leaves $h(s)=C(s)+\mu C(P-s)$, which is strictly concave on $[0,P]$. Its stationarity
   condition is $1/(1+s)=\mu/(1+P-s)$, which gives
   $s^*=(1+P-\mu)/(1+\mu)\in(0,P)$ because $1/(1+P)<\mu<1$. For $P=3$ and $\mu=2/3$, $s^*=2$.
4. So the unique maximizer is $\theta^*=(\mathrm{diag}(2,0),\mathrm{diag}(0,1))$, and
   $\max f=V_{12}$.

*At $\theta^*$, receiver 3 is strictly the bottleneck.* With
$H_3Q_1H_3^{\mathsf T}=\begin{psmallmatrix}1&1\\1&1\end{psmallmatrix}$, we get
$c_3(\theta^*)=\tfrac12\log_2\bigl(\det\begin{psmallmatrix}4&1\\1&2\end{psmallmatrix}/\det\begin{psmallmatrix}2&1\\1&2\end{psmallmatrix}\bigr)=\tfrac12\log_2(7/3)\approx0.6112<C(2)=c_2(\theta^*)$.
Hence $G(\theta^*)\le0.6112+\tfrac23\cdot\tfrac12\approx0.9445<V_{12}$.

*Conclusion.* Suppose $\max_\Theta G=V_{12}$, attained at some $\theta'$. Then
$f(\theta')\ge G(\theta')=V_{12}=\max f$, so $\theta'=\theta^*$. But then $G(\theta^*)=V_{12}$,
which contradicts the bound above. So $\max_\Theta G<V_{12}$.

### Claim 4

Claims 1–3 give $\ell(p)=V_{12}>\max_\Theta G\ge\sup_{\mathrm{gaussianRegion}}\ell$. So
$p\notin\mathrm{gaussianRegion}$, while $p\in\mathrm{capacityRegion}$, and $P=3>0$. The objects
match the frozen statement exactly: $r=t=2$, `Gains 2 2`, receivers indexed `0,1,2` with $H_1,H_2,H_3$
above, and rate coordinate `0` equal to $R_0$.

### Claim 5

Steps 1–3 of Claim 3 use only $1/(1+P)<\mu<1$. The bottleneck step needs only
$c_3(\theta^*)<c_2(\theta^*)$. With $H_3e_2=(\beta,1)^{\mathsf T}$ and $q=P-s^*>0$, the value of
$c_3$ is $\tfrac12\log_2\bigl(1+s^*(1+q)/(1+q+\beta^2q)\bigr)<C(s^*)$ whenever $\beta\ne0$. The
receiver-3 decoder of Claim 1 works for every $\beta$: subtract $\beta v(\hat m_1)$.

## Verification

- Claims 1–5: paper proofs, written in this file and self-checked. No independent reviewer yet.
- Claim 6: `code/rg_gap.py` (numpy/scipy, Nelder–Mead, 400 seeded restarts per problem, about
  2 min). It estimates three things:
  1. $\max_\Theta G$ over all three receivers: 1.094499. Maximizer near
     $K_0\approx\begin{psmallmatrix}2.11&0.38\\0.38&0.07\end{psmallmatrix}$,
     $Q_1\approx\begin{psmallmatrix}0.03&-0.14\\-0.14&0.79\end{psmallmatrix}$.
  2. The same maximum with receiver 2 alone: 1.125815, which equals $V_{12}$ at $\theta^*$. This
     confirms the analytic maximizer of $f$.
  3. The largest $R_1$ that $\mathcal{R}_{\mathrm G}$ reaches at $R_0=C(2)$.

  A first exploratory run (same model, 300 restarts) gave $\max G\approx1.094499$. It also gave
  $1.125815$ for $f$ restricted to receivers $\{1,2\}$, and $1.661$ for receiver 3 alone. Receiver
  3 alone is not a valid bound, which is why Claim 3 goes through the uniqueness argument rather
  than through $c_3$ alone. Local search only bounds the maximum from below. The strict inequality
  of Claim 3 rests on the proof, not on these numbers.
- **Lean.** Done; see the Lean addendum at the end. `verify_proof.py --verify` passes with
  axioms `propext`, `Classical.choice`, `Quot.sound` only.

## Dead ends

- **Compactness/uniqueness route for Lean (superseded).** The exclusion argument of Claim 3 uses
  compactness of $\Theta$ and a unique maximizer. That is awkward to formalize. The Lean addendum
  replaces it with a quantitative two-case argument on a sibling witness, which took about 550
  lines.
- **Purely scalar or degraded examples cannot work.** With $t=1$, or with all receivers degraded
  in one order, $\mathcal{R}_{\mathrm G}$ contains the superposition-coding capacity region. With
  identical receivers 1 and 2 the problem collapses to two receivers, where Geng–Nair applies and
  $\mathcal{R}_{\mathrm G}$ is tight. We checked this by hand: consecutive DPC order on equal
  channels reproduces a single layer. With parallel channels where receiver 1 sees both antennas
  and receivers 2 and 3 each see one, a cloud split across antennas emulates the per-antenna
  non-unique decoding, and no gap appears. The gap needs receiver 3 to see receiver 1's private
  layer as *interference* on the cloud's direction while also being able to decode it.

## Catalog consequence (needs a statement-fix PR by the catalog owner)

`Statement` is false, provably on paper. The problem's real content is the Gaussian optimality of
a richer scheme. A repaired statement should encode a candidate region that allows Gaussian layers
decoded by receiver subsets, with superposition and non-unique decoding: Claim 8. An alternative
is to restrict the open question to configurations that exclude this mechanism. Two items belong
in the problem file's background:

- Nair–El Gamal's strict-improvement phenomenon already occurs in the Gaussian MIMO setting (this
  file).
- Gohary–Davidson (IEEE Trans. IT 59(1):76–103, 2013) settle a two-subchannel product special case
  with a common message and three private messages. In their setting, superposition coding with
  subset-decoded layers and Gaussian signalling is optimal. The catalog's literature list missed
  this.

## Novelty check

We looked in the following places:

- the problem file and its references;
- Geng–Nair (2014);
- Nair–El Gamal (2009), arXiv:0712.3327;
- Gohary–Davidson, arXiv:0911.0660 (v1 read, pp. 1–18). They treat a product of two unmatched
  degraded Gaussian BCs with $M_0$ and three private messages, with *separate* per-subchannel
  powers. It is a special case of the problem's channel class with a different power constraint;
- Yoo–Liu–Liang (ChinaCom 2010; Gaussian product, three receivers, degraded message sets);
- web searches (December 2026) for "three-receiver Gaussian MIMO broadcast common message
  superposition dirty paper suboptimal" and "three-receiver vector Gaussian broadcast degraded
  message sets indirect decoding", which turned up Ekrem–Ulukus arXiv:1106.2522 and
  Asadi–Ong–Johnson arXiv:1608.03377.

We found no paper that states $\mathcal{R}_{\mathrm G}$ as a conjecture, consistent with the
problem file. The *mechanism* is not new: a receiver decodes another receiver's layer to get the
common message, which is Nair–El Gamal's indirect-decoding insight. Gohary–Davidson's optimal
schemes already use subset-decoded layers. What is new here is only the explicit refutation of
this catalog formulation, with a short complete proof. It should be read as a correction of an
over-narrow candidate region, not as a significant research result.

## References

- No prior attempts on this problem. We consulted
  `attempts/degraded-message-sets-bc-three-receivers/` (filenames only, for context on indirect
  decoding).
- C. Nair and A. El Gamal, "The capacity region of a class of three-receiver broadcast channels
  with degraded message sets," IEEE Trans. Inf. Theory 55(10):4479–4493, 2009.
- Y. Geng and C. Nair, IEEE Trans. Inf. Theory 60(4):2087–2104, 2014.
- R. H. Gohary and T. N. Davidson, "The capacity region of a product of two unmatched Gaussian
  broadcast channels with three particular messages and a common message," IEEE Trans. Inf.
  Theory 59(1):76–103, 2013; arXiv:0911.0660.
- H. Weingarten, Y. Steinberg, S. Shamai, IEEE Trans. Inf. Theory 52(9), 2006.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, 2011, Ch. 3, 5, 8.

## Addendum: Lean formalization (2026-12-11, claude-opus-5-5)

`lean/InfoTheory/Solutions/GaussianMimoBcCommonMessage.lean` proves
`theorem disproof : ¬ InfoTheory.Problems.GaussianMimoBcCommonMessage.Statement`.
`python3 scripts/verify_proof.py --verify gaussian-mimo-bc-common-message-three-receivers` reports
VERIFIED. It uses axioms `propext`, `Classical.choice` and `Quot.sound` only (leanchecker +
CheckSolution).

**The witness differs from Claims 1–4 but belongs to the family of Claim 5.** It uses
$H_3=\begin{psmallmatrix}1&10\\0&1\end{psmallmatrix}$ ($\beta=10$), $P=4$ and the functional
$R_0+\tfrac12R_1$. The excluded achievable point is
$p'=(\tfrac12\log_2 3.99,\ \tfrac12\log_2 1.99,\ 0,\ 0)$. Formalizing found no error in the paper
proof. The witness was changed only so that explicit bounds could replace compactness and
uniqueness.

1. `rate_bound`: every single-scheme rate vector satisfies $R_0+R_1/2\le\tfrac14\log_2 31$.
   - (L1) and (L2) come from $2\times2$ determinant submodularity in
     `PaperProofs/GaussianLogDetSupport.lean`.
   - `core_dichotomy` is a real-variable dichotomy. Write $s=k_{11}+q_{11}$.
     - Either $(1+s)^2\det(I+Q)\le31(1+q_{11})^2$, so receiver 2 alone gives the bound.
     - Or the following box holds: $q_{11}<1/31$, $|s-3|<0.58$, $k_{22}<0.086$, $q_{22}>0.47$,
       $|q_{12}|\le0.23$ and $|k_{12}|\le0.56$. Inside it, receiver 3's determinant ratio is
       at most 2 and $\det(I+Q)\le3$. Since $4\cdot3\le31$, the bound holds.
   - Each step is a low-degree `nlinarith` call.
   - Numerically, $\max_\Theta\min(\cdot,\cdot)\approx25.1$. The threshold is 31.
2. `gaussianRegion_subset`: the half-space is closed and convex, so it contains the closed convex
   hull.
3. `isAchievable_witness` formalizes the scheme of Claim 1.
   - The code is an AWGN code of power 3 on antenna 0 and one of power 1 on antenna 1.
   - Receiver 3 decodes $M_1$, subtracts $10\,v(\hat m_1)$ and then decodes $M_0$.
   - Each MIMO noise row maps to `awgnNoise n 1` (`map_row`). A union bound
     (`witness_errorProb_le`) and message averaging (`avg_le`) finish the error analysis.
4. $3.99^2\cdot1.99=31.68>31$.

**Reusable support.** `lean/InfoTheory/PaperProofs/GaussianLogDetSupport.lean` covers
$\psi_G(A)=\log_2\det(I+GAG^{\mathsf T})$ for two receive antennas and any $t$. It contains
`logDet_gram_submodular`, `logDet_gram_subadditive`, `logDet_gram_mono`,
`det_one_add_submodular` and `psd2_entries`. All are proved by explicit $2\times2$ algebra, with
no spectral theory.

The original witness ($\beta=1$, $P=3$) is not formalized.
