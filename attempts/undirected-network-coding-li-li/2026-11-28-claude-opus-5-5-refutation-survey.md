---
problem: undirected-network-coding-li-li
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

The Li–Li conjecture has been refuted in three independent, unrefereed preprints from October
2026. Two of them came out on the same day.

- **Braverman–He**, "The Multiple Unicast Conjecture is False", arXiv:2610.10108v1
  (7 Oct 2026). They give an explicit instance on a 182-vertex, 735-edge subgraph of the
  PG(2,9) incidence graph. A causal scalar linear code over $\mathbb F_9$ serves 157 sessions
  at rate 1, while routing is at most $147/157$.
- **Zhang–Li–Li**, "Network Coding Can Beat Routing in Undirected Multiple-Unicast Networks",
  arXiv:2610.09367v1 (7 Oct 2026). The instance is subcubic with leaf terminals and a binary
  linear code. The authors formalized it in Lean (github.com/iQua/li-li-conjecture).
- **Li–Li–Liu**, arXiv:2610.20079 (v1 14 Oct 2026, now v4). The counterexample is built from
  OpenAI's integer-multiplication circuit and applied to external-memory sorting.

I re-checked the Braverman–He certificate by an independent exact computation from the data
printed in their paper: all 157 sessions decode, and every session has hop distance exactly 5.
I also checked by hand that their instance fits the catalog's Core models
`undirectedCodingThroughput` and `undirectedRoutingThroughput`. Together these give, on paper,
coding $\ge 19/20 > 147/157 \ge$ routing, so the frozen `Statement` is false. The argument is a
`[sketch]` only in the routine step of embedding the code into the Lean coding model. The
recommended catalog status is `claimed-resolved`. A Lean disproof built on the Braverman–He
instance looks feasible with bounded effort; the plan is below.

## Approach

1. Search arXiv for 2025–2026 work on the conjecture, starting from the positive partial
   result of Liu–Li–Li (arXiv:2610.33655). Its introduction cites the refutations as [3]
   and [4].
2. Fetch all three refutations and read the theorem statements and models.
3. Recompute the Braverman–He deterministic certificate (their Sec. 4 and Appendix A) from
   first principles in exact $\mathbb F_9$ arithmetic.
4. Compare their model with the catalog's Core definitions, line by line.

## Claims

1. **[proved]** *(The papers exist and claim a refutation.)*
   - arXiv:2610.10108v1: Braverman, He, 7 Oct 2026, cs.IT.
   - arXiv:2610.09367v1: X. Zhang, B. Li, Z. Li, 7 Oct 2026, cs.IT. Its subtitle is
     "A Formally Verified Counterexample to the Li–Li Conjecture".
   - arXiv:2610.20079v4: B. Li, Z. Li, S. Liu, v1 14 Oct 2026.

   All three assert a finite undirected multiple-unicast network on which the common coding
   rate strictly exceeds the maximum common fractional-routing rate. Liu–Li–Li
   (arXiv:2610.33655v2) and Li–Li–Liu both describe the conjecture as refuted by
   Zhang–Li–Li and by Braverman–He. Both refutations also note that by the
   Braverman–Garg–Schvartzman (ITCS 2017) amplification the gap grows as
   $\Omega((\log n)^{c})$. The flow-cut gap keeps it at $O(\log n)$.
2. **[proved]** (exact computation, code in `code/bh_verify.py`) *(The Braverman–He
   certificate is correct as printed.)* Build the network from the paper's conventions:
   - $\mathbb F_9=\mathbb F_3[\theta]/(\theta^2+1)$ with $\eta_r=(r\bmod3)+\lfloor r/3\rfloor\theta$;
   - the 91 normalized triples $v_0,\dots,v_{90}$;
   - candidate edges $e_{10i+r}$;
   - the 175 deleted indices $R$, the order $\pi$, and the sets $C$ and $J$ from Appendix A
     and Sec. 4, with $B=R\setminus(C\cup J)$.

   The computation then confirms the following:
   - (a) the physical graph has 735 edges and is connected;
   - (b) with physical edges oriented earlier-to-later in $\pi$ and deleted edges
     later-to-earlier, every vertex has in-degree and out-degree 5, and
     $d^+_C(v)=d^-_J(v)$;
   - (c) at every vertex exactly five incident values are known when it is processed:
     incoming physical edges, own sources on incoming $B$-edges, and zeros on $C$-edges. The
     $5\times5$ interpolation system is nonsingular at every vertex;
   - (d) simulated symbolically, with every edge value a vector in $\mathbb F_9^{157}$, the
     value each sink $t_q$ outputs on its $B$-edge is exactly the unit vector $e_q$, for all
     157 sessions;
   - (e) every session has hop distance exactly 5 in the physical graph, so the distances sum
     to 785;
   - (f) there are 66 distinct sources and 67 distinct sinks, and no vertex is both.

   Perturbations break the check, so it is not vacuous. Dropping the cubing at line
   vertices gives 0/157 correct decodings. Swapping one $C$/$J$ entry or using another
   $\mathbb F_9$ ordering violates (b). The edge vectors are dense, with on average 108 of
   157 coordinates nonzero.
3. **[proved]** *(Routing bound in the catalog's flow model.)* For the Braverman–He network
   $\mathcal N$ (unit capacities on the 735 edges, 157 pairs), the catalog's routing
   throughput satisfies $\lambda_{\rm route}(\mathcal N)\le 735/785 = 147/157$. The proof
   is in Details §1. It uses only the Core flow definition and (e).
4. **[sketch]** *(Coding bound in the catalog's code model.)*
   $\lambda_{\rm code}(\mathcal N)\ge 19/20$. Run three independent copies of the
   Braverman–He code in parallel. Each edge transmission then carries an element of
   $\mathbb F_9^3$, i.e. fewer than $729 < 2^{10}$ values. Take $N=10$, $T=182$ rounds
   (vertex $\pi_t$ transmits in round $t$), and $M=729$ messages per session. The details
   are in §2; the only unwritten parts are bookkeeping.
5. **[sketch]** *(The frozen Statement is false.)* Claims 3 and 4 give
   $\lambda_{\rm code}\ge 19/20 > 147/157\ge\lambda_{\rm route}$ on an instance with
   `numPairs = 157 > 0` and all `src i ≠ dst i`. Both `sSup`s are over sets that are
   nonempty and bounded above (`routing_set_bdd`, `coding_set_bdd` in
   `Known/Certificates/UndirectedNetworkCodingLiLi.lean`), so the inequality is not a
   junk-value artefact.
6. **[proved]** *(No catalog defect.)* The frozen Statement asks a question that was
   genuinely posed (Li–Li 2004; Harvey–Kleinberg–Lehman 2004/2006), and its models are
   faithful. The refutation is a mathematical resolution of the problem, not a modelling
   error.

## Details

### §1. Proof of Claim 3

Let `flow` be feasible at rate $\lambda$ in `undirectedRoutingThroughput`. Since
$c(u,u)=0$ and $c(u,v)=0$ off the 735 edges, the edge constraint forces `flow i u v = 0`
there.

Fix a session $i$ and let $\varphi_i(v)=\min(d_G(s_i,v),5)$, where $d_G$ is the hop
distance. Then $\varphi_i(s_i)=0$ and $\varphi_i(t_i)=5$, and
$\varphi_i(v)-\varphi_i(u)\le1$ on every edge.

Write $\Delta_i(v)=\sum_u f_i(u,v)-\sum_u f_i(v,u)$ for the net inflow of session $i$ at
$v$. Conservation gives $\Delta_i(v)=0$ for $v\notin\{s_i,t_i\}$, and the source equation
gives $\Delta_i(s_i)=-\lambda$. Since $\sum_v\Delta_i(v)=0$, also $\Delta_i(t_i)=\lambda$. Hence
$$5\lambda=\sum_v\varphi_i(v)\Delta_i(v)=\sum_{u,v}f_i(u,v)\big(\varphi_i(v)-\varphi_i(u)\big)
\le\sum_{u,v}f_i(u,v).$$
Summing over the 157 sessions and using the shared-capacity constraint for both orders of
each pair,
$$785\lambda\le\sum_{u,v}\sum_i f_i(u,v)=\tfrac12\sum_{u,v}\sum_i\big(f_i(u,v)+f_i(v,u)\big)
\le\tfrac12\sum_{u,v}c(u,v)=735.$$

### §2. Embedding the code (Claim 4)

The Lean code model is `undirectedCodingThroughput` in `Core/Coding.lean`. The embedding sets
$V=$ `Fin 182`, `numPairs = 157`, and `src`/`dst` from (f).

- **Messages.** $M=729$ and $N=10$. Then $2^{N\cdot 19/20}=2^{9.5}<729$, because
  $2^{19}=524288<531441=729^2$. So $\lambda=19/20$ satisfies `M ≥ 2^(N·λ)`. Identify `Fin 729`
  with $\mathbb F_9^3$.
- **Schedule.** Use $T=182$ rounds. In round $t$ vertex $\pi_t$ sends, on each outgoing
  physical edge $(\pi_t,w)$, the three copies of its interpolated value, encoded as a
  number below 729. So `bits t π_t w = 10`. Every other `bits` entry and every other
  `edgeVal` is 0.
- **Shared capacity.** Each physical edge is used once, in one direction, so
  $\sum_t(\text{bits}_{t,u,v}+\text{bits}_{t,v,u})=10=N\cdot c(u,v)$. Non-edges carry nothing,
  and `bits t u u = 0`.
- **Locality and causality.** Vertex $\pi_t$'s round-$t$ transmissions are $\mathbb F_9$-linear
  in its own sources (the sessions with `src = π_t`) and in values received in rounds
  $t'<t$, since every in-neighbour precedes it in $\pi$. In other rounds it sends 0.
- **Zero-error decoding.** Sink $t_q$ outputs its interpolated $B$-edge value from incoming
  transmissions. Claim 2(d), plus the linearity lemma "actual value = symbolic vector ·
  message" (induction along $\pi$), shows this equals $x_q$ in each copy for **every**
  message tuple. So `msg₁ q = msg₂ q` whenever the incoming transmissions agree.

With five parallel copies ($9^5<2^{16}$) the rate would be $>0.99$. Three copies already
suffice.

### §3. Lean formalization plan (the main Lean target from this sweep)

The target is `Solutions/UndirectedNetworkCodingLiLi.lean` with
`theorem disproof : ¬ InfoTheory.Problems.UndirectedNetworkCodingLiLi.Statement`.

1. **$\mathbb F_9$.** Use a 9-element type, e.g. `Fin 9` with $a+3b\leftrightarrow a+b\theta$
   and table-free `Nat` formulas for $+$ and $\times$. Prove the commutative-ring axioms
   needed for the linearity lemma by `decide` (at most $9^3$ cases each). Do not use
   `GaloisField 3 2`; the kernel cannot evaluate in it.
2. **Data.** $R$, $\pi$, $C$, $J$ as literal lists (about 550 numbers). Then $T$, the
   incidence and $e_{10i+r}$ as computable definitions. The per-vertex interpolation is
   precomputed: for each vertex and each outgoing edge, five $\mathbb F_9$ coefficients on the
   known values, 182·5·5 numbers produced by the script. Lean only checks them.
3. **Symbolic check.** A `Bool`-valued checker computes the 735 symbolic vectors in
   $\mathbb F_9^{157}$ along $\pi$ and tests decoded $= e_q$ for all $q$. That is about
   $6\times10^5$ $\mathbb F_9$ multiply-adds over `Nat`, proved by `decide`. This is
   heavy but bounded; if it is too slow, split it per vertex. No `native_decide`, since the
   audit rejects `Lean.ofReduceBool`.
4. **Generic lemmas.**
   - (i) Linearity of a causal linear code over a commutative ring: the actual edge values
     equal the symbolic vectors dotted with the message.
   - (ii) The potential bound of §1 for `undirectedRoutingThroughput`, stated for any
     network and any 1-Lipschitz integer potentials. The potentials
     $\varphi_q=\min(d_G(s_q,\cdot),5)$ become data, 157×182 small numbers, checked by
     `decide` on the 735 edges.
5. **Assembly.**
   - Use `le_csSup` with `coding_set_bdd` to get coding $\ge 19/20$.
   - Use `csSup_le` with `routing_set_zero_mem` to get routing $\le 147/157$.
   - Conclude `≠`.

**Effort estimate:** one to two weeks of agent time, comparable to the SDPI disproof
(exact-rational certificate plus generic lemmas). The only risk is kernel time in step 3.

**Alternative route.** Bridge from the Zhang–Li–Li Lean development (Lean 4.34.1, standard
axioms per its README; not built here) in the style of `External/CourtadeKumar.lean`. That
needs a model bridge from their path-based routing and fixed-schedule codes to the Core
definitions. Their instance is defined recursively and is astronomically large, so there is
no finite data to check, and the bridge would have to go through their abstract theorems. The
Braverman–He route is self-contained, and I recommend it.

### §3a. Kernel-check prototype (core Lean, no Mathlib)

`code/` holds generators and their outputs. The generated Lean files are standalone and import
nothing.

- `bh_export.py` writes `bh_data.json`. For each vertex in the order $\pi$ it records the five
  known incident values (incoming physical edge, own source, or public zero) and, for each
  outgoing physical or $B$ edge, the five $\mathbb F_9$ coefficients that express the
  transmitted or decoded value in terms of them. It then re-checks the decoding identity
  from the exported data alone.
- `bh_export_bits.py` writes `BHCheckBits.lean`, a `Bool` checker with theorems
  `bhb_numDecoded : numDecoded = 157` and `bhb_check : checkAll = true`, both by
  `decide +kernel`.
  - Vectors in $\mathbb F_9^{157}=(\mathbb F_3^{157})^2$ are stored as four `Nat` bitmasks,
    with $+1$ bits and $-1$ bits for each $\mathbb F_3$ component.
  - $\mathbb F_3$-vector addition is six `Nat.land`/`Nat.lor`/`Nat.xor` operations. The
    kernel evaluates these with GMP, so the whole check is about $10^5$ bignum operations.
- `bh_export_routing.py` writes `BHRouting.lean`. It contains the 735 edges, the 157 pairs
  and the potentials $\varphi_q=\min(d_G(s_q,\cdot),5)$, each packed into one `Nat` at 3 bits
  per vertex and read back with a shift and a mask. A list-based version of this file was
  also too slow and memory-hungry in the kernel. The file proves
  `theorem bhRouting : checkRouting = true` by `decide +kernel`. The theorem checks
  $\varphi_q(s_q)=0$, $\varphi_q(t_q)=5$, and that $\varphi_q$ is 1-Lipschitz on every
  edge, for every $q$.
- A soundness proof would connect `checkAll = true` to the operational statement. It needs
  `Nat.testBit` lemmas for the bitmask operations, plus the linearity lemma of §3,
  step 4(i). That proof has not been written.
- *Dead end.* A first checker that stored vectors as `List Nat` was evaluated lazily by the
  kernel and passed 2.7 GB RSS within a minute, so it was abandoned. Bit-slicing removes the
  laziness: every stored vector is a single literal.
- Results: all three files typecheck. Timings are in Verification.

### §4. Retarget suggestion (for the catalog maintainers; not applied)

Once the disproof is recorded, the natural open question is the size of the undirected
multiple-unicast coding gap. It lies between $\Omega((\log n)^{c})$ (Braverman–He Cor. 1.2;
Zhang–Li–Li Thm VI.2) and $O(\log n)$ (flow-cut gap). Is it $\Theta(\log n)$? I found no
verbatim posing of this question, so it would need a provenance quote before freezing
(cf. T5 in the methodology paper).

## Verification

- All three refutations were fetched from arXiv (PDFs, 2026-11-28). Their abstracts and main
  theorems were read. For Braverman–He, Sec. 4 and Appendix A were read in full, and Sec. 3 and Appendix B in part.
- Claim 2 was recomputed independently from the printed conventions. The script is exact
  (integer $\mathbb F_9$ arithmetic) and runs in under a second:
  `python3 -I attempts/undirected-network-coding-li-li/code/bh_verify.py` exits 0 when all
  checks pass. Braverman–He's own repository and verifier were not used.
- Kernel checks (Lean v4.36.0, core only, `decide +kernel`, no `native_decide`; one shared
  pool slot, 2026-11-28):
  - `code/BHCheckBits.lean` proves `bhb_numDecoded` (157 decoded outputs are actually
    tested) and `bhb_check` (all 157 decode to the right unit vector). 5.4 s user time,
    including elaboration of the data.
  - Negative control: the same file with one decoding coefficient changed
    (5 → 6 in the last step) proves `checkAll = false`, in 5.3 s.
  - `code/BHRouting.lean` proves `bhRouting` (157 potentials, 1-Lipschitz on all 735 edges,
    0 at $s_q$, 5 at $t_q$), in 4.6 s.
  - These are computational certificates only. The soundness lemmas that tie them to
    `undirectedCodingThroughput` and `undirectedRoutingThroughput` (§3, step 4) are not
    written, so this is not yet a Lean disproof.
- Not checked:
  - Braverman–He's dimension proof (Appendix B), which the explicit simulation makes
    unnecessary;
  - their nondeterministic construction (Sec. 3, 744 edges);
  - the Zhang–Li–Li proofs and Lean development;
  - the Li–Li–Liu construction;
  - the OpenAI preprints ("Integer multiplication below n log n", 23 Sep 2026; "Finite tensor
    savings and exact Fourier circuits", 25 Sep 2026), cited by Braverman–He and Li–Li–Liu
    as also implying a refutation.

## Dead ends

None. The first explicit certificate examined was correct.

## References

- M. Braverman, Z. He, "The Multiple Unicast Conjecture is False," arXiv:2610.10108v1, 2026.
- X. Zhang, B. Li, Z. Li, "Network Coding Can Beat Routing in Undirected Multiple-Unicast
  Networks," arXiv:2610.09367v1, 2026; Lean: github.com/iQua/li-li-conjecture.
- B. Li, Z. Li, S. Liu, "Undirected Multiple-Unicast Network Coding and Faster External-Memory
  Integer Sorting," arXiv:2610.20079v4, 2026.
- S. Liu, Z. Li, B. Li, "When Multiple-Unicast Feasibility Is Equivalent to Single-Sink
  Routability," arXiv:2610.33655v2, 2026. It proves equality of coding and routing
  feasibility under a pairwise max-flow condition on the destinations, and the
  Langberg–Médard conjecture.
- K. Cai, G. Han, M. Yang, W. Zang, "Proof of the Langberg–Médard Multiple Unicast Conjecture,"
  arXiv:2610.33497v1, 2026 (independent proof of the unit-capacity Langberg–Médard conjecture).
- S. Liu, L. Que, Z. Li, B. Li, "On the Multiple-Unicast Conjecture: Beyond Cut Metrics,"
  arXiv:2608.06070v1, 2026. It proves the conjecture for at most five terminal locations
  and for two further classes.
- M. Braverman, S. Garg, A. Schvartzman, "Coding in undirected graphs is either very helpful
  or not helpful at all," ITCS 2017 (cited for amplification; not re-read).
