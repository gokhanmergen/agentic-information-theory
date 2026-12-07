---
problem: pir-coded-collusion-capacity
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

# Fresh-context referee of the Full-Paper draft `paper/mds-tpir-asymptotic-capacity`

This is a refereeing record, not a new theorem. It checks the expanded manuscript (commit `cda3b459`): the asymptotic
capacity \(1-(K+T-1)/N\), the value \(C(4,2,2,2)=8/13\) obtained with an \(\mathbb F_2\)-linear scheme on \(\mathbb F_4\)
storage, and the storage-field-linear cap \(3/5\). The full report is in
`paper/mds-tpir-asymptotic-capacity/REVIEW.md` (round 4). It builds on
`2026-12-06-claude-opus-5-5-subfield-scheme-8-13.md`, `…-lean-converse-8-13.md`,
`…-lean-assembly-8-13-and-fq-linear-cap.md` and `…-full-paper-draft.md`.

## Verdict

The paper qualifies as a Full Paper on the merits, with scores Correctness 5, Novelty 4, Significance 4 (borderline) and
Exposition 4, the last conditional on two wording fixes. Status remains `major-update` until the drafter retitles and
qualifies the abstract (R1–R2 in REVIEW.md) and the coordinator replays the Lean checks.

## Claims

1. **[proved]** (by exhaustive computation; script below) The scheme specified by Tables II–IV of the manuscript
   meets three conditions:
   - **zero-error.** The 13 lifts of every template have rank 13 and contain the 8 coordinate functionals of
     \(W_1\).
   - **exact 2-private.** For every server pair, the multiset of query-subspace pairs over all
     \(6\cdot180\cdot180\) seeds is the same under both requests.
   - **rate \(8/13\).** It downloads \(3+3+3+4=13\) bits per 8-bit file.

   Table III satisfies identity (3), and Table IV spans the templates. I rebuilt the scheme from the paper's text
   only, not from the Lean data.
2. **[proved]** (finite computation) The facts used in the paper's explanation all hold:
   - \(\dim J(V)=8\) and \(\dim J(U)=5\).
   - The pairwise \(V\)-intersections are lines except for \(\{2,4\}\), so their dimensions sum to 5.
   - Template 0 alone is not private for \(\{1,2\},\{1,3\},\{1,4\},\{2,3\}\).
3. **[proved]** (counterexample) The draft's sentence "for an \(\mathbb F_2\)-subspace \(Y\subseteq\mathbb F_4^L\) the
   \(\mathbb F_2\)-span of \(\{y\otimes g\}\) has dimension \(4\dim_{\mathbb F_2}Y\)" is false in general. The span is
   \((\mathbb F_4Y)\otimes\mathbb F_4^2\), of dimension \(4\dim_{\mathbb F_4}(\mathbb F_4Y)\). For \(Y=\mathbb F_4(1,0)\) it has dimension 4, not 8.
   I corrected it in `main.tex`. The value 8 does hold for every plane in Table II. The sentence was explanatory
   and no proof used it.
4. **[proved]** (by hand re-derivation) The following proofs are correct line by line:
   - Theorem 2 and its squeeze to Theorem 1.
   - Proposition 3, the star product.
   - Lemma 1(i)–(iv) and the four-rotation proof of Proposition 1.
   - Lemmas 2–3 and the App. B reduction for Remark 3. The reduction is unformalized and labelled as such.
5. **[proved]** (Lean, replayed) Every numbered theorem, proposition and lemma matches a kernel-checked declaration,
   as listed in the REVIEW.md map. `lake build` succeeded, and `lake env leanchecker` exited 0 on
   `MdsPir4222Converse`, `MdsPirSubfieldRate`, `MdsPirLinearCapLemmas` and `MdsPirCosetRigidity`.
6. **[heuristic]** Novelty: I found no prior rate above \(3/5\) at \((4,2,2,2)\) under full 2-collusion, and no
   subfield-linear or array-code MDS-TPIR scheme. Searches are listed in REVIEW.md round 4, and web search is not
   exhaustive.
7. **[proved]** (reading of Sun–Jafar arXiv v2, §2 and §7.4.1) The transfer of \(8/13\) to Sun–Jafar's model in
   Remark 1 is valid, because their storage is any information-theoretically MDS code and Thm 4 bounds every such
   code. In that model the scheme is a vector-linear scheme over \(\mathbb F_2\) on a binary MDS array code. Their scalar
   prime-field code is still open.

## Dead ends

None. This is a refereeing pass.

## Reproducibility

These scripts were run outside the repository and are summarized here.
- `verify4222.py` encodes \(\mathbb F_4\) as 2-bit integers with \(\omega^2=\omega+1\) and \(\mathrm{Tr}(z)=z+z^2\). It
  builds \(V_n,U_n,\ell_n^t,m_n^t\) from Table II and \(R_n^t=\{(v,u):\lambda(v)=\mu(u)\}\), with
  \(\Phi_{g,h}(f_1,f_2)=(f_1g,f_2h)\) and \(\sigma\) the swap. It computes each lift as a 16-bit
  \(\mathbb F_2\)-functional on \((W_1,W_2)\).
  - **Decoding.** It checks the rank of each template and that \(W_1\) or \(W_2\) is recoverable on 27 771 seeds.
  - **Privacy.** For each pair it compares `Counter`s of (frozenset, frozenset) subspace pairs over all 194 400 seeds.
  - Run time is about 80 s.
- `cert.py` checks identity (3) against Table III and the bases of Table IV.
- `tens.py` and `tens2.py` compute the \(\mathbb F_2\)-dimension of \(\mathrm{span}\{y\otimes g\}\): 4 for
  \(\mathbb F_4(1,0)\), and 8 for every plane in Table II.

## Verification

Pending: coordinator replay of the Lean checks and acceptance after R1–R2.
