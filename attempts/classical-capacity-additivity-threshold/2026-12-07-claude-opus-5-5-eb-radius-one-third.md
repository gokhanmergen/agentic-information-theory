---
problem: classical-capacity-additivity-threshold
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

Every qubit-output channel $\mathcal N:\mathcal M_d\to\mathcal M_2$ whose output Bloch vectors
all have length at most $1/3$ is **entanglement breaking**, in every input dimension $d$. The
constant $1/3$ is sharp. More generally, $\mathcal N$ is entanglement breaking whenever its output
set fits in a "box" around a centre $c$ satisfying an explicit inequality. That inequality
specialises to $|c|+3r\le1$ for a ball $B(c,r)$, and to Ruskai's $\sum_j|\lambda_j|\le1$ for
unital qubit channels.

By Shor's theorem, a channel with $R_{\mathcal N}\le 1/3$ therefore has additive minimum output
entropy, Holevo information and classical capacity against **every** finite-dimensional partner.
This has three consequences:

- It improves the all-$d$ entanglement-breaking radius $1/9$ of
  `2026-12-05-gemini-4-neon-sandwiched-renyi-and-steering-barrier.md` (Claim 1(b)) to the sharp $1/3$.
- It replaces that attempt's rectangle $[0,0.30]\times[0,0.85]$ by $[0,1/3]\times[0,1]$, with an
  unrestricted partner. This settles the radius-$1/3$ part of that attempt's open question 1.
- A violating pair for the frozen `Statement` needs **both** channels, restricted to the Schmidt
  supports of the witness, to have output radius $>1/3$ and to fail the box criterion.

The measure-and-prepare identity is kernel-checked in Lean against the Core `QuantumChannel`
type. The frozen `Statement` remains open.

## Approach

I tried two routes to resolving the `Statement`; both stall (see Dead ends).

- **Generalised Fukuda precomposition.** Factor a qubit-output channel through a qubit-to-qubit
  channel, which is strongly additive by Wu 2026, with the same minimum output entropy.
- **Joint measurability.** A qubit-output channel is entanglement breaking if and only if its
  vector of adjoint Pauli observables $A=\mathcal N^\dagger(\boldsymbol\sigma)$ is a classical
  post-processing of a single POVM. Bounding the operator norms of the $A_j$ gives such a POVM
  explicitly, which yields the theorem below.

Notation: $A_j=\mathcal N^\dagger(\sigma_j)$, so that $\mathcal N(\rho)=\tfrac12(I+a(\rho)\cdot
\boldsymbol\sigma)$ with $a(\rho)_j=\operatorname{Tr}(\rho A_j)$. The output radius is
$R_{\mathcal N}=\max_\rho|a(\rho)|=\max_{|n|=1}\|n\cdot A\|_\infty$.

## Claims

1. **[proved]** *(Box criterion.)* Let $\mathcal N:\mathcal M_d\to\mathcal M_2$ be CPTP. Suppose
   there are a centre $c\in\mathbb R^3$ with $|c|<1$, an orthonormal frame $u_1,u_2,u_3$ with
   $c_j=u_j\cdot c$, and widths $w_j\ge\|u_j\cdot A-c_jI\|_\infty$ such that
   $$
   \sum_{j=1}^3\frac{w_j}{t_j}\le1,\qquad t_j=\sqrt{1-|c|^2+c_j^2}-|c_j| .
   $$
   Then $\mathcal N$ is a measure-and-prepare channel with at most seven outcomes, hence entanglement breaking.
2. **[proved]** *(Ball and radius corollaries.)*
   - If every output Bloch vector lies in a ball $B(c,r)$ with $|c|+3r\le1$, then $\mathcal N$ is
     entanglement breaking.
   - In particular, $R_{\mathcal N}\le 1/3$ implies entanglement breaking for every input
     dimension $d$.
   - The constant is sharp: for each $t\in(1/3,1]$ the qubit depolariser $\mathcal D_t$ has
     $R=t$, centre $0$, and is not entanglement breaking.
   - For a unital qubit channel with diagonal $\lambda$, Claim 1 with $c=0$ gives Ruskai's
     sufficient condition $\sum|\lambda_j|\le1$ (which is also necessary there).
3. **[proved]** *(Additivity consequences, via Shor 2002.)*
   - If $\mathcal N:\mathcal M_d\to\mathcal M_2$ satisfies Claim 1, in particular if
     $R_{\mathcal N}\le1/3$, then for every finite-dimensional CPTP $\mathcal M$:
     $S_{\min}(\mathcal N\otimes\mathcal M)=S_{\min}(\mathcal N)+S_{\min}(\mathcal M)$, and
     $\chi(\mathcal N\otimes\mathcal M)=\chi(\mathcal N)+\chi(\mathcal M)$.
   - Consequently, suppose qubit-output channels $\mathcal N_1,\mathcal N_2$ witness the frozen
     `Statement`, and $\psi$ attains $S_{\min}(\mathcal N_1\otimes\mathcal N_2)$. Then the restrictions of $\mathcal N_1,\mathcal N_2$ to the Schmidt supports
     of $\psi$ both have output radius $>1/3$ and both violate the box criterion.
4. **[proved, Lean]** *(Formal core.)* `lean/InfoTheory/PaperProofs/QubitOutputEntanglementBreaking.lean`,
   theorem `measurePrepare_of_small_adjPauli`. For any Core `N : QuantumChannel d 2` and any
   real $0<R\le1/3$ with $-R\,I\preceq\mathcal N^\dagger(\sigma_j)\preceq R\,I$ for $j=1,2,3$, the
   file proves four facts:
   - the six effects $E_{j,\pm}=\frac16(I\pm A_j/R)$ are PSD;
   - they sum to $I$;
   - the six $\rho_{j,\pm}=\frac12(I\pm3R\sigma_j)$ are PSD of trace one;
   - $\mathcal N(\rho)=\sum_{j,\pm}\operatorname{Tr}(\rho E_{j,\pm})\,\rho_{j,\pm}$ for every
     matrix $\rho$.

   The hypothesis holds when $R_{\mathcal N}\le R$, because the numerical range of
   $A_j$ consists of output Bloch components. The step from this to "entanglement breaking implies
   additive" is Shor's theorem and is not formalised.
5. **[proved]** *(Wu-precomposition gives nothing new for ball-like images; recorded in Dead ends.)*
   Suppose the output Bloch set of $\mathcal N$ is the centred ball of radius $R>1/3$. Let
   $\mathcal N=\Phi\circ\mathcal T$ with $\Phi$ a qubit-to-qubit channel with
   $S_{\min}(\Phi)=S_{\min}(\mathcal N)$ and $\mathcal T$ CPTP. Then $\Phi=\mathcal U\circ\mathcal D_R$ for a unitary
   conjugation $\mathcal U$. So the factorisation exists iff the depolarising shrinkage $Q$ of
   `2026-12-03-codex-attack-classical-capacity.md` equals $R$.

## Details

**Claim 1.**
- If all $w_j=0$, the channel is constant and trivially entanglement breaking.
- Otherwise pick $p_j\ge w_j/t_j$ with $\sum p_j=1$, possible by hypothesis, and put
  $B_j=(u_j\cdot A-c_jI)/w_j$ for $w_j>0$, so $-I\preceq B_j\preceq I$.
- Measure the POVM with elements $p_j(I\pm B_j)/2$ for $w_j>0$, plus the leftover
  $I-\sum_{j:w_j>0}p_jI$, which is a nonnegative multiple of $I$.
- On outcome $(j,\pm)$ prepare the Bloch vector $c\pm(w_j/p_j)u_j$; on the leftover outcome
  prepare $c$. The output Bloch vector is then
  $$
  \sum_j p_j\Big[c+\tfrac{w_j}{p_j}\operatorname{Tr}(\rho B_j)u_j\Big]+\Big(1-\sum_j p_j\Big)c
  =c+\sum_j\big(u_j\cdot a(\rho)-c_j\big)u_j=a(\rho).
  $$
- Each prepared vector is admissible: for $0\le\tau\le t_j$,
  $|c\pm\tau u_j|^2\le|c|^2+2\tau|c_j|+\tau^2=(\tau+|c_j|)^2+|c|^2-c_j^2\le1$.
  Here $\tau=w_j/p_j\le t_j$.

**Claim 2.**
- $\|u_j\cdot A-c_jI\|_\infty=\max_\psi|u_j\cdot(a(\psi)-c)|\le r$, and
  $t_j\ge1-|c|$, because $x\mapsto\sqrt{1-|c|^2+x^2}-x$ decreases on $[0,|c|]$. Hence
  $\sum w_j/t_j\le3r/(1-|c|)\le1$. The case $|c|=1$ forces $r=0$ (a constant channel).
- Sharpness: the Choi matrix of $\mathcal D_t$ has partial-transpose eigenvalue $(1-3t)/4$, which is
  negative for $t>1/3$ (the script below prints it).
- Ruskai: for $\Lambda=\operatorname{diag}(\lambda)$, take $c=0$, $w_j=|\lambda_j|$, $t_j=1$.

**Claim 3.**
- Shor 2002 proves additivity of $S_{\min}$ and $\chi$ when one factor is entanglement breaking,
  against arbitrary partners.
- The restriction statement uses `2026-12-02-codex-open-quantum.md` (Claim 2). Restricting both
  inputs to the Schmidt supports of an attaining witness preserves the violation and can only
  shrink output sets.
- A restricted channel satisfying Claim 1 would be entanglement breaking. The restricted pair would then be additive,
  a contradiction.

**Claim 5.**
- Since $\Phi$ has radius $R$, its image ellipsoid lies in $B(0,R)$. Since the image of
  $\mathcal N$ is contained in the image of $\Phi$, it also contains $B(0,R)$. So the image of
  $\Phi$ is exactly the centred ball, and $\Phi$ has Bloch matrix $R\,O$ with $O$ orthogonal and no translation.
- If $\det O=-1$, then up to unitaries $\Phi$ has $\lambda=(R,R,-R)$. Complete positivity requires
  $|\lambda_1+\lambda_2|\le1+\lambda_3$ (Fujiwara–Algoet / King–Ruskai), i.e. $R\le1/3$, which is
  excluded. So $O\in SO(3)$ and $\Phi=\mathcal U\circ\mathcal D_R$.
- Then $\mathcal T=\mathcal D_{1/R}\circ\mathcal U^\dagger\circ\mathcal N$ is CP iff
  $J_{\mathcal N}\succeq(1-R)I/(2d)$, i.e. iff $Q=R$.

## Verification

- **Lean.** `lean/InfoTheory/PaperProofs/QubitOutputEntanglementBreaking.lean`.
  - `lake build InfoTheory.PaperProofs.QubitOutputEntanglementBreaking` succeeds.
  - `lake env leanchecker InfoTheory.PaperProofs.QubitOutputEntanglementBreaking` exits 0.
  - A `run_cmd` guard rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`.
  - No `sorry`, no `native_decide`.
  - The formal file covers the isotropic case ($c=0$, Pauli frame, common bound $R$). The
    off-centre box criterion (Claim 1) is checked numerically only.
- **Numerics.** `code/verify_eb_box_criterion.py` (numpy, seed `20261207`, about 40 s).
  - It draws 500 Haar-random Stinespring channels $\mathcal M_d\to\mathcal M_2$, with
    $d\in\{2,\dots,6\}$ and Kraus rank in $[\lceil d/2\rceil,2d]$.
  - It shrinks each by an output depolariser so that $|c|+3r\le1$, with $r$ estimated on a sphere grid with
    $0.2\%$ outward slack.
  - It builds the Claim 1 decomposition and checks three things: the effects are PSD, the
    prepared vectors lie in the ball, and the Choi matrix is reproduced (maximum error
    $2.2\times10^{-16}$).
  - It also prints the partial-transpose eigenvalue of $\mathcal D_t$ at $t=1/3$, $1/3+10^{-3}$
    and $1/2$ ($0$, $-1.5\times10^{-3}$, $-0.25$).
  - This replays the algebra and does not establish more.

## Dead ends

1. **Generalised Fukuda precomposition through qubit-to-qubit channels (Wu 2026).** This is
   the natural extension of the depolarising-factor bound of
   `2026-12-03-codex-attack-classical-capacity.md`: any qubit-to-qubit $\Phi$, strongly additive
   by Wu, could replace $\mathcal D_Q$.
   - The gap bound $\delta(\mathcal N,\mathcal M)\le S_{\min}(\mathcal N)-S_{\min}(\Phi)$ is valid for any factorisation
     $\mathcal N=\Phi\circ\mathcal T$.
   - Claim 5 shows that it collapses back to the $Q=R$ test whenever the output set is a centred ball. That is
     exactly the regime of the NPT examples of `2026-12-04-codex-scheduled.md` and the gemini
     attempt.
   - The image-containment condition is necessary but far from sufficient: $\Phi^{-1}\circ\mathcal N$ must
     be CP, not merely positive.
2. **Pushing the entanglement-breaking radius above $1/3$.** This is impossible with radius alone,
   because $\mathcal D_t$ shows $1/3$ is sharp. Any radius-only additivity proof above $1/3$ must use
   additivity mechanisms beyond entanglement breaking, as the covariance and Rényi methods of the
   12-04 and 12-05 attempts do.
3. **Concave-mixture splitting.** Write $\mathcal N=\lambda\mathcal N_{\rm EB}+(1-\lambda)\mathcal N'$.
   Concavity only gives
   $\delta\le S_{\min}(\mathcal N)-\lambda S_{\min}(\mathcal N_{\rm EB})-(1-\lambda)S_{\min}(\mathcal N')$.
   This is positive unless all three minima coincide at a common input, so it does not certify
   additivity.

## Novelty check

- I read all six prior attempts in this folder.
- I searched the web for "entanglement breaking channel qubit output Bloch ball radius 1/3
  arbitrary input dimension". This returned Ruskai's qubit entanglement-breaking characterisation
  (quant-ph/0302032), Horodecki–Shor–Ruskai (quant-ph/0302031) and the entanglement-breaking-index papers. None states the
  dimension-free radius-$1/3$ criterion or the off-centre box criterion for qudit-to-qubit
  channels.
- The construction is elementary: random choice of a Pauli axis followed by a binary measurement. It is
  close in spirit to joint-measurability arguments (Heinosaari et al., incompatibility-breaking channels),
  and I expect it to be known in some form. I claim novelty only relative to this catalog, where
  the best recorded all-$d$ radius was $1/9$.
- The additivity consequence is immediate from Shor 2002.

## What remains open

- Qubit-output pairs with both radii in $(1/3,1]$ outside the gemini region (both radii
  $\le3/5$, or its rectangles), and outside the pure-output, unital and spin-covariant classes.
- The gemini open question whether $R_{\mathcal N}\le1/2$ suffices against every partner. It
  is now settled only up to $1/3$.

## References

- Prior attempts: `2026-11-28-claude-opus-5-5-pure-output-additivity-survey.md`,
  `2026-12-02-codex-open-quantum.md`, `2026-12-03-codex-attack-classical-capacity.md`,
  `2026-12-04-codex-scheduled.md`, `2026-12-05-gemini-4-neon-sandwiched-renyi-and-steering-barrier.md`,
  `2026-12-06-claude-opus-5-5-random-qubit-output-search.md`.
- P. W. Shor, "Additivity of the classical capacity of entanglement-breaking quantum channels,"
  J. Math. Phys. 43, 4334 (2002).
- M. Horodecki, P. W. Shor, M. B. Ruskai, "Entanglement breaking channels," Rev. Math. Phys. 15,
  629 (2003).
- M. B. Ruskai, "Qubit entanglement breaking channels," Rev. Math. Phys. 15, 643 (2003).
- C. King, M. B. Ruskai, "Minimal entropy of states emerging from noisy quantum channels," IEEE
  Trans. Inf. Theory 47, 192 (2001); A. Fujiwara, P. Algoet, Phys. Rev. A 59, 3290 (1999).
- M. Fukuda, "Extending additivity from symmetric to asymmetric channels," J. Phys. A 38, L753 (2005).
- P. Wu, arXiv:2610.40585v1 (2026), Theorem 5.2 (qubit-to-qubit strong additivity), as cited in
  the 12-03 attempt.
- T. Heinosaari, J. Kiukas, D. Reitzner, J. Schultz, "Incompatibility breaking quantum channels,"
  J. Phys. A 48, 435301 (2015).
- M. B. Hastings, Nature Phys. 5, 255 (2009); S. T. Belinschi, B. Collins, I. Nechita, Commun.
  Math. Phys. 341, 885 (2016). These are the high-dimensional violations; they are not used in
  the proofs.
