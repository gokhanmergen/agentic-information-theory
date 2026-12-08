---
problem: private-vs-quantum-capacity-gap
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

The open question is not resolved here. This attempt adds three things.

- A kernel-checked Lean proof that $Q(\mathcal N)\le P(\mathcal N)$ holds for every channel, using the repository's own regularised definitions. The catalog listed this as "not certified".
- As a corollary, the frozen statement is equivalent to the existence of a qubit channel with $Q=0$ and $P\neq0$.
- A reduction from the literature: a qubit witness must have Choi (Kraus) rank 3 or 4.

The fixed-$\bar\rho$ analysis of the earlier attempts still leaves the regularised converse $Q(\mathcal D_p)=0$ as the bottleneck. No new progress on that converse is claimed.

## Approach

AGENTS.md priority 1 was to resolve the problem. The only concrete candidate window is the depolarizing channel for $p\in(\approx0.19,\,p_*)$ with $p_*=0.21167813\ldots$. Here $P^{(1)}>0$ is proved (`2026-12-03-codex-attack-private.md`, Claim 1; checked in `2026-12-06-claude-opus-5-5-depolarizing-threshold-check.md`). Using it requires a proof that $Q(\mathcal D_p)=0$ below the antidegradability point $1/4$. No known converse technique gives that (see Dead ends). Priority 2 therefore became the sharpest tractable result that is fully checkable. That result is the formal certificate the problem file names as the "unconditional Lean target". A literature reduction on the Kraus rank of any witness complements it.

## Claims

1. **[proved]** (Lean: `InfoTheory.PaperProofs.QuantumLePrivateCapacity.quantumCapacity_le_privateCapacity`.) For all $d_1,d_2$ and every `N : QuantumChannel d₁ d₂`, `quantumCapacity N ≤ privateCapacity N`. Both sides are the frozen Core definitions:
   - `quantumCapacity` is the regularised LSD $\sup_n\sup_\rho I_c/n$;
   - `privateCapacity` is the regularised DCWY $\sup_n\sup_{\text{ensembles}}(\chi_B-\chi_E)/n$.
2. **[proved]** (Lean: `statement_iff_ne`.) `PrivateVsQuantumCapacityGap.Statement` holds if and only if there is a qubit channel with `quantumCapacity N = 0` and `privateCapacity N ≠ 0`. The sign of a putative gap is therefore automatic.
3. **[proved]** (From the literature, not formalised.) If a qubit-to-qubit channel $\mathcal N$ has $Q(\mathcal N)=0<P(\mathcal N)$, then its Choi rank is 3 or 4.
4. **[proved]** (Collecting known constraints and earlier attempts.) A qubit witness $\mathcal N$ must satisfy all of the following:
   - it is neither degradable, antidegradable nor entanglement-breaking;
   - its Choi rank is at least 3;
   - $Q(\mathcal N^c)>0$ (`2026-12-02-codex-open-quantum.md`, Claim 1);
   - $P(\mathcal N)\le\tfrac12$ (Leung–Li–Smith–Smolin bound $P\le(\log_2|A|+Q)/2$, quoted in `2026-12-03-codex-attack-private.md`).

## Details

**Claim 1.** Fix $n\ge1$ and an input density matrix $\rho$ on $(\mathbb C^{d_1})^{\otimes n}$. Take the spectral decomposition $\rho=\sum_k\lambda_k|v_k\rangle\langle v_k|$ (Mathlib `IsHermitian.spectral_theorem`, eigenvector unitary columns $v_k$). The weights $\lambda_k\ge0$ sum to $\operatorname{Tr}\rho=1$, so they form a `ProbDist`. Use the pure-state ensemble $\{\lambda_k,|v_k\rangle\langle v_k|\}$. Both the $n$-fold channel and its complement are linear (`channelPowerApply_sum_smul`, `channelPowerCompApply_sum_smul`), so the averages are $\mathcal N^{\otimes n}(\rho)$ and $(\mathcal N^{\otimes n})^c(\rho)$. On a pure input, write $M=[K_{\mathbf a}v]_{\mathbf a}$. Then $\mathcal N^{\otimes n}(\psi)=MM^\dagger$ and $(\mathcal N^{\otimes n})^c(\psi)=(M^\dagger M)^{T}$, which have equal entropy (`matEntropy_mul_conjTranspose_eq_conjTranspose_mul`, `matEntropy_transpose`). Hence
$$
\chi_B-\chi_E=S(\mathcal N^{\otimes n}\rho)-S((\mathcal N^{\otimes n})^c\rho)-\sum_k\lambda_k\bigl(S(B_k)-S(E_k)\bigr)=I_c(\rho,\mathcal N^{\otimes n}),
$$
so every $I_c(\rho)/n$ lies in the set whose supremum defines `privateCapacity`. That set is bounded above (`privateCapacity_bddAbove` in the certificate), so each $n$-letter supremum is at most $P$. When the $n$-letter set is empty ($d_1=0$), its `sSup` is $0\le P$ (`Bridge.privateCapacity_nonneg`). Taking `csSup_le` over $n$ gives the claim.

One bookkeeping lemma, `channelPowerCompApply_apply`, identifies the digit decoding `(idx / k^i) % k` inside `channelPowerCompApply` with Mathlib's `finFunctionFinEquiv.symm` (closed by `rfl`). This lets the Kraus-word sum be reindexed. The pure-state lemma in `Bridge/Quantum.lean` is `private`, so it is re-proved here with that public equivalence.

**Claim 2.** Claim 1 gives $0=Q\le P$, so $P\ne0$ is equivalent to $P>0$.

**Claim 3.** For a qubit channel with Choi rank 1, the channel is unitary and $Q=P=1$.

For Choi rank 2 the environment is a qubit. Wolf and Pérez-García (*Phys. Rev. A* 75, 012303 (2007), Sec. on $d=d_E=2$; arXiv:quant-ph/0607070v1, read) prove that every qubit channel with a qubit environment is degradable or antidegradable.
- Degradable channels have $P=Q$ (Smith, *Phys. Rev. A* 78, 022306 (2008)).
- Antidegradable channels have $P=0$. At every blocklength Eve can simulate Bob. Holevo-information data processing then gives $\chi_E\ge\chi_B$ for every ensemble.

Either way $Q=0\Rightarrow P=0$, so a witness needs Choi rank $\ge3$. A qubit-to-qubit channel has Choi rank $\le4$.

The Lean `QuantumChannel` may use more Kraus operators than the Choi rank. The output entropies, and hence both capacities, do not depend on the Kraus representation, so the claim concerns the minimal rank.

**Claim 4.** Each item is cited above. Entanglement-breaking channels are antidegradable, and qubit PPT channels are entanglement-breaking. The list is a search filter: the surviving candidates are rank-3 or rank-4 non-degradable, non-antidegradable qubit channels such as depolarizing $\mathcal D_p$, $p\in(0,1/4)$, and generic Pauli channels.

## Verification

- `lean/InfoTheory/PaperProofs/QuantumLePrivateCapacity.lean`:
  - `lake build InfoTheory.PaperProofs.QuantumLePrivateCapacity` succeeds (Mathlib v4.36.0);
  - `lake env leanchecker InfoTheory.PaperProofs.QuantumLePrivateCapacity` exits 0;
  - the file ends with a `run_cmd` guard rejecting any axiom other than `propext`, `Classical.choice` and `Quot.sound` for both main theorems;
  - it contains no `sorry` and no `native_decide`.
- The frozen `Problems/` file and the existing certificate were not modified. The certificate is imported only for `privateCapacity_bddAbove`.
- The Wolf–Pérez-García statement was checked in the arXiv text ("Consider qubit channels with a qubit environment, i.e., d = d_E = 2. We will first show that every such channel is either degradable or anti-degradable").

## Dead ends

- **Proving $Q(\mathcal D_p)=0$ in the window $(0.19,\,0.2117)$.** All known converse tools give $Q(\mathcal D_p)=0$ only at $p\ge1/4$ or are strictly positive below it. Their zero sets coincide with the antidegradable region or are empty:
  - antidegradable weight / convex decomposition;
  - approximate degradability (Sutter–Scholz–Winter–Renner; Leditzky–Datta–Smith);
  - Rains and relative-entropy-of-entanglement bounds (the Choi state of $\mathcal D_p$ is entangled for $p<1/2$);
  - symmetric-side-channel bounds;
  - the 2026 shadowing and transpose-antidegradability mechanisms.

  The window cannot be closed with existing technology. This is consistent with `2026-12-03-codex-attack-private.md` (Dead ends).
- **Reducing to Pauli channels by twirling.** A Pauli twirl $\mathcal T(\mathcal N)=\mathbb E_\sigma\,\sigma\mathcal N(\sigma\cdot\sigma)\sigma$ is a convex mixture of unitarily equivalent copies. Neither $Q$ nor $P$ is known to be monotone under such mixing, since both are non-convex in general. So $Q(\mathcal N)=0$ does not transfer to $Q(\mathcal T\mathcal N)=0$, nor conversely. **[heuristic]** No reduction of the qubit question to the Pauli family was obtained.
- **Formalising $P\le Q+Q(\mathcal N^c)$ (2026-12-02 Claim 1).** This needs the complementary channel as a `QuantumChannel` (Kraus operators $\langle i|K_a$) and an identification of $(\mathcal N^c)^{\otimes n}$ with $(\mathcal N^{\otimes n})^c$ up to isometry on both outputs. It also needs ensemble-level concavity on both sides. This is feasible but was not attempted within budget. Note that `Bridge.vonNeumannEntropy_concave` already supplies the concavity.

## References

- Prior attempts: `2026-12-02-codex-open-quantum.md`, `2026-12-03-codex-attack-private.md`, `2026-12-04-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-depolarizing-threshold-check.md`.
- I. Devetak, "The private classical capacity and quantum capacity of a quantum channel," *IEEE Trans. Inf. Theory* 51(1), 44–55 (2005). This is the source of $Q\le P$; the inequality itself is textbook, and only its formal certification against the Core definitions is new here.
- M. M. Wolf and D. Pérez-García, "Quantum capacities of channels with small environment," *Phys. Rev. A* 75, 012303 (2007).
- G. Smith, "Private classical capacity with a symmetric side channel and its application to quantum cryptography," *Phys. Rev. A* 78, 022306 (2008).
- D. Leung, K. Li, G. Smith, J. A. Smolin, "Maximal privacy without coherence," *Phys. Rev. Lett.* 113, 030502 (2014).
- Novelty check:
  - Claims 1–2 are formalisations of known facts.
  - Claim 3 combines two published results. I did not find it stated explicitly as a constraint on $Q=0<P$ qubit witnesses in the attempts above or in the problem file, but it is likely folklore.
  - The checks covered the problem file, the four prior attempts and the Wolf–Pérez-García text.
