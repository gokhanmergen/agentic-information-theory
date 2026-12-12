---
problem: network-coding-zero-error-vs-vanishing-error
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt proves a **relativization barrier**. Change the model in one place: let a single
interior node have a *prescribed* function, namely the coordinatewise integer adder of two
binary words, and keep every other node free. Then both questions behind this problem fail on
a 6-vertex DAG with incomparable source vertices.
- Zero error versus vanishing error: $C_0\le 0.49723<\tfrac12=C_\varepsilon$.
- The zero-error edge-removal property: removing edges of capacity $\lambda\to0$ costs a
  constant $\ge 0.00277$ in zero-error rate.

Without the prescription the same network has $C_0=C_\varepsilon=\tfrac12$ by routing.

The gap comes from the binary adder channel (BAC), via the Austrin–Kaski–Koivisto–Nederlof
(IEEE T-IT 2018) bound on unbalanced uniquely decodable code pairs. Two 2026 preprints imply a
two-source, no-co-location version with gap $0.75$ versus $<0.7401$, conditional on them being
correct.

**Consequence.** Every "black-box" conversion fails on this family, even one that uses
arbitrarily many blocks and arbitrary per-source pre-encoders and sink post-processing. So
does every argument that stays valid when one merging node is frozen. Any proof of
$C_0=C_\varepsilon$ for directed acyclic networks must therefore reprogram the nodes where
independent sources meet. The co-located conversion of Langberg–Effros keeps all interior
nodes fixed. It is consistent with this barrier only because co-located encoders produce
non-product input sets. The general problem remains open.

## Approach

All prior attempts in this folder (`2026-12-02-codex-open-codes.md`,
`2026-12-03-codex-attack-edge-removal.md`,
`2026-12-06-gemini-4-neon-causal-binning-terminal-collapse.md`) treat the inner network code's
interior encoders as fixed. So does the exponent-boosting reformulation of
`2026-12-08-claude-opus-5-5-quasi-uniform-dichotomy.md`. Their obstructions are for
*one-shot* transformations:
- product restriction (codex 12-03, Claim 2);
- coordinated restriction (gemini Claims 4–5);
- concatenation, a heuristic dead end (12-08, Dead ends; gemini Dead end 1).

The natural question was whether *multi-block* fixed-interior conversions could still work.
They cannot, and the reason is an old open-looking problem. With interior nodes fixed, a
merging node is a deterministic multiple-access channel (MAC). A zero-error conversion for it
is a uniquely decodable code pair (UDCP), and for the BAC the UDCP region is known to be
strictly smaller than the Shannon region.

Langberg–Effros's own conversion "uses the exact same network coding at internal nodes"
(arXiv:1102.3162, §III). Their super-node version (Remark 3.1) uses vanishing-rate
coordination. Coordination survives a frozen adder (Claim 5), so in the frozen world the
discontinuity sits exactly at coordination rate $0$. That is the edge-removal statement.

## Claims

Notation. Blocklength $t$; each unit edge carries one of $2^t$ symbols, read as a word in
$\{0,1\}^t$; $M_t=\max(1,\lfloor2^{tr}\rfloor)$; rates are in bits per $t$, as in the frozen
model.

**The network $\mathcal N_\star$** (valid as a frozen `MultiSourceDAG 6 3`):
- vertices $0=s_1$, $1=s_2$, $2=u$, $3=a$, $4=b$, $5=\tau$;
- sources 1 and 2 at $s_1$, source 3 at $s_2$;
- unit edges $s_1\to u$, $s_2\to u$, $u\to a$, $u\to b$, $a\to\tau$, $b\to\tau$;
- $\tau$ demands $\{1,2,3\}$; there are no other demands.

$s_1$ and $s_2$ are incomparable.

**The adder-prescribed model.** The symbols on $u\to a$ and $u\to b$ are required to be a
function of $y=x_1+x_2\in\{0,1,2\}^t$. Here $x_1,x_2\in\{0,1\}^t$ are the symbols on
$s_1\to u$ and $s_2\to u$, and the sum is over $\mathbb Z$ coordinatewise. Every other node
(the sources, $a$, $b$, $\tau$, and the encoder of $u$ applied to $y$) is free. Write
$C_0^{+},C_\varepsilon^{+}$ for the capacities of this model, defined exactly like the frozen
ones.

1. **[proved]** (Free network.) $C_0(\mathcal N_\star)=C_\varepsilon(\mathcal N_\star)=\tfrac12$.
2. **[proved]** (Adder family.) $C_\varepsilon^{+}(\mathcal N_\star)=\tfrac12$. For every
   $r<\tfrac12$ and all large $t$ there are adder-prescribed codes at symmetric rate $r$ with
   average error $\to0$. The proof uses the standard deterministic-MAC coding theorem.
3. **[proved]**, given Theorem 1 of Austrin–Kaski–Koivisto–Nederlof (AKKN).
   (Zero-error barrier.) Every zero-error code on $\mathcal N_\star$ in the adder-prescribed
   model has symmetric rate $\log_2 M/t\le\rho_\star$. Here $\rho_\star=0.497230\ldots$ is the
   root of $\rho=0.4228+\sqrt{1-2\rho}$. Hence
   $$C_0^{+}(\mathcal N_\star)\le\rho_\star<\tfrac12=C_\varepsilon^{+}(\mathcal N_\star).$$
4. **[proved]** (Black-box conversions fail; corollary of 3.) A *black-box conversion* of a
   code family $\{c_t\}$ on $\mathcal N_\star$ is defined as follows:
   - it picks blocklengths $t_1,\dots,t_n$ (any $n$) and runs $c_{t_1},\dots,c_{t_n}$ with all
     non-source nodes unchanged;
   - each source vertex maps its *own* new messages to inner messages for the $n$ blocks;
   - $\tau$ applies any function to its $n$ views.

   Every zero-error black-box conversion of the adder family of Claim 2 has rate
   $\log_2N/\sum_jt_j\le\rho_\star$, although the family has vanishing error at every rate
   $<\tfrac12$. This covers:
   - product restriction (codex 12-03);
   - every per-source concatenation, outer code or permutation scheme (12-08 Claim 5; gemini
     Dead end 1);
   - any mixture of blocklengths.
5. **[proved]** (Zero-error edge removal fails in the prescribed model.) Build
   $\mathcal N_\star^{\lambda}$ from $\mathcal N_\star$ as follows (a capacitated DAG):
   - insert encoder vertices $e_1,e_2$, so that $s_i\to e_i\to u$ replaces $s_i\to u$;
   - add a vertex $\sigma$ with unit edges $s_1\to\sigma$ and $s_2\to\sigma$;
   - add two edges $\sigma\to e_1$ and $\sigma\to e_2$ of capacity $\lambda$, carrying
     $\lfloor2^{\lambda t}\rfloor$ symbols.

   In the adder-prescribed model:
   - every $r<\tfrac12$ is zero-error achievable on $\mathcal N_\star^{\lambda}$ for every
     $\lambda>0$;
   - removing the two $\lambda$-edges leaves $C_0^{+}\le\rho_\star$;
   - the vanishing-error capacity is $\tfrac12$ with and without them.

   So removing edges of total capacity $2\lambda\to0$ lowers the zero-error capacity by at
   least $\tfrac12-\rho_\star>0.00277$ and the vanishing-error capacity by $0$. In the free
   model both capacities are $\tfrac12$ for every $\lambda\ge0$.
6. **[proved]**, conditional on Theorem 1.2 of L. Yu, arXiv:2609.33625 (Sept 2026,
   unrefereed), or on R. Zhang, arXiv:2608.05762 (Aug 2026, unrefereed).
   (Two sources, no co-location.) Let $\mathcal N_2$ be $s_1\to u$, $s_2\to u$,
   $u\to a\to\tau$, $u\to b\to\tau$, with one source at each $s_i$ and $\tau$ demanding both.
   - Free model: $C_0=C_\varepsilon=1$.
   - Adder-prescribed model: $C_\varepsilon^{+}=\tfrac34$, while $C_0^{+}<0.740032$ (Yu), or
     $<0.7442$ (Zhang).
7. **[proved]**, given AKKN and Claim 1 of `2026-12-03-codex-attack-edge-removal.md`.
   (Exponent ceiling for adder families.) Take adder-prescribed codes on $\mathcal N_\star$ at
   symmetric rate $r$ with error $\le2^{-tE+o(t)}$. Then
   $\min(r,E)\le0.4228+\sqrt{1-2r}$. So for $r\in(\rho_\star,\tfrac12)$ the error exponent is
   below $r$. Equivalently, BAC code pairs with average error at rates $(1-\delta,\beta)$ and
   $\beta>0.4228+\sqrt\delta$ have average-error exponent at most $0.4228+\sqrt\delta$.
8. **[heuristic]** (Methodological reading.) Claims 3–5 relativize every argument whose
   validity survives freezing one merging node as an adder. Such an argument cannot prove
   $C_0=C_\varepsilon$, or zero-error edge removal, for directed acyclic networks.
   - Among the known positive results, the co-located conversion (Langberg–Effros Thm 1;
     Chan–Grant) and the coordinated super-node conversion relativize, and stay true here.
     The reason is that co-location or coordination breaks the product structure of the MAC
     inputs.
   - Gemini's chain theorem and routing certificates do not relativize. They reprogram
     interior nodes.

   A proof for incomparable source vertices must therefore exploit the programmability of the
   nodes where their information meets. A separating instance, if one exists, must likewise
   make every reprogramming of those nodes costly. In $\mathcal N_\star$, routing is a cheap
   reprogramming.

## Details

**Claim 1.**
- *Converse.* Every bit of sources 1 and 2 reaches $\tau$ only through the edge $s_1\to u$.
  For codes with error $\varepsilon$, Fano's inequality gives
  $2\log M\le t+1+2\varepsilon\log M$, so $2r\le(1+1/t)/(1-\varepsilon)$ and
  $C_\varepsilon\le\tfrac12$.
- *Achievability.* Take $r=\tfrac12$ and $M=\lfloor2^{t/2}\rfloor$, so $M^2\le2^t$. Then:
  - $s_1$ sends $(w_1,w_2)$ injectively on $s_1\to u$, and $s_2$ sends $w_3$;
  - $u$ forwards $(w_1,w_2)$ on $u\to a$ and $w_3$ on $u\to b$;
  - $a$ and $b$ forward, and $\tau$ reads everything.

  This is zero-error for every $t$. ∎

**Claim 2.** Since $\tau$'s view is a function of $y$, the prescribed network is the
deterministic BAC $y=x_1+x_2$ used $t$ times. The input of user 1 carries the pair
$(w_1,w_2)$, at rate $R_1=2r$, and user 2 carries $w_3$, at rate $R_2=r$. The view $y$ fits on
the two unit paths through $a$ and $b$, because $3^t\le4^t$. For a deterministic MAC with
independent uniform inputs, the region $R_1<H(Y|X_2)=1$, $R_2<H(Y|X_1)=1$,
$R_1+R_2<H(Y)=\tfrac32$ is achievable with average error $\to0$ at all large blocklengths.
This is the Ahlswede–Liao MAC coding theorem; see Cover–Thomas, Thm 15.3.1. For $r<\tfrac12$
we have $2r<1$, $r<1$ and $3r<\tfrac32$. The bound $C^+_\varepsilon\le\tfrac12$ is Claim 1's
converse, which uses only the cut. ∎

**Claim 3.**
1. *Reduction lemma.* Take a zero-error adder-prescribed code with $M$ messages per source.
   Let $f_1:[M]^2\to\{0,1\}^t$ and $f_2:[M]\to\{0,1\}^t$ be the symbols on $s_1\to u$ and
   $s_2\to u$; $f_1$ is a function of the messages at $s_1$, which are $(w_1,w_2)$.
2. $\tau$'s view is a function of $f_1(w_1,w_2)+f_2(w_3)$, and $\tau$ decodes every triple. So
   $(w_1,w_2,w_3)\mapsto f_1(w_1,w_2)+f_2(w_3)$ is injective. Hence $f_1$ and $f_2$ are
   injective, and $A=f_1([M]^2)$ and $B=f_2([M])$ form a UDCP with $|A|=M^2$ and $|B|=M$.
3. *AKKN Theorem 1* (arXiv:1605.00462, restated in §5): if $A,B\subseteq\{0,1\}^n$ is a UDCP
   with $|A|\ge2^{(1-\epsilon)n}$ and $|B|=2^{\beta n}$, then $\beta\le0.4228+\sqrt\epsilon$.
   It holds for every $n$. Their proof reduces to large $n$ via the tensor product
   $(A^k,B^k)$.
4. Apply it with $n=t$, $\beta=\rho:=\log_2M/t$ and $\epsilon:=1-2\rho\ge0$; note
   $|A|=M^2\le2^t$. This gives $\rho\le0.4228+\sqrt{1-2\rho}$.
5. The map $\rho\mapsto\rho-\sqrt{1-2\rho}$ is increasing on $[0,\tfrac12]$, so
   $\rho\le\rho_\star$. Computing the root: put $s=\sqrt{1-2\rho}$; then
   $s^2+2s-0.1544=0$, so $s=\sqrt{1.1544}-1=0.074430$ and $\rho_\star=(1-s^2)/2=0.497230$.
   The code checks this.
6. Zero-error achievability of $r$ needs $\lfloor2^{tr}\rfloor\le2^{t\rho_\star}$ for large
   $t$, so $r\le\rho_\star$. ∎

**Claim 4.** A black-box conversion over $n$ blocks of total length $T=\sum t_j$ is an
adder-prescribed code of length $T$:
- the source maps compose with the inner source encoders;
- the inner relay is the adder in every block, and a sum of concatenations is the
  concatenation of the sums;
- $\tau$ sees a function of the length-$T$ sum.

Step 2 of Claim 3 then gives a UDCP with $|A|=N^2$ and $|B|=N$ in $\{0,1\}^T$, so
$\log_2N/T\le\rho_\star$. Nothing here uses the specific family. Any conversion whose output
keeps $u$ as an adder is bounded the same way. ∎

**Claim 5.**
- *Upper side ($\lambda$-edges removed).* $\sigma$ has no out-edges, and $e_1,e_2$ see only
  their own source vertex. So the symbols entering $u$ are functions of $(w_1,w_2)$ and of
  $w_3$ respectively, and Claim 3 applies verbatim.
- *Vanishing error.* Claim 2's family runs unchanged with $e_i$ forwarding, and the cut bound
  $\tfrac12$ is unaffected by the new edges. So $C^+_\varepsilon=\tfrac12$ with and without
  them.
- *Lower side ($\lambda>0$): self-contained diagonal binning, after Langberg–Effros Thm 1 and
  Remark 3.1.*
  1. Fix $r'<r<\tfrac12$ and an inner adder code at rate $r$ with $M=\lfloor2^{tr}\rfloor$
     messages per source and error $\varepsilon\le\tfrac14$. Let $G\subseteq[M]^3$ be its
     success set, with $|G^c|\le\varepsilon M^3$.
  2. Put $L=\lceil3\log_2M\rceil+1$ and $N=\lfloor M/L\rfloor$. Then $L\ge3\log_2N+1$, and
     $L\le M/5$ for large $t$.
  3. Pick independent uniform permutations $\pi_1,\pi_2,\pi_3$ of $[M]$. The bin of a new
     message $y\in[N]$ for source $i$ is $\{\pi_i(yL+j):j\in[L]\}$. The bins of one source
     are disjoint.
  4. Fix $\bar y\in[N]^3$. Given the first $j-1$ diagonal tuples
     $(\pi_i(y_iL+j'))_{i}$, $j'<j$, the $j$-th diagonal tuple is uniform on a product of
     three sets of size $M-j+1$. So it is bad with probability at most
     $\varepsilon M^3/(M-L)^3\le\varepsilon(5/4)^3<2\varepsilon\le\tfrac12$.
  5. Hence $\Pr[\text{all }L\text{ diagonal tuples bad}]\le2^{-L}$. A union bound over the
     $N^3$ triples gives $N^32^{-L}<1$, so some permutations give every $\bar y$ a good index
     $j(\bar y)$.
  6. The code works as follows:
     - $\sigma$ receives $(w_1,w_2)$ and $w_3$ on its unit in-edges, computes $j(\bar y)$, and
       sends it to $e_1$ and $e_2$. This needs $\log_2L=O(\log t)\le\lambda t$ bits for large
       $t$.
     - $e_1$ feeds $x_{1}=\pi_1(y_1L+j)$ and $x_2=\pi_2(y_2L+j)$ to the inner encoder of
       $s_1$, and $e_2$ feeds $x_3=\pi_3(y_3L+j)$.
     - $u$ is still the adder.
     - $\tau$ runs the inner decoder, which is correct because the tuple is in $G$, and
       outputs $y_i=\lfloor\pi_i^{-1}(x_i)/L\rfloor$.
  7. This is zero-error with $N\ge M/(3tr+2)-1$ new messages per source, which exceeds
     $\lfloor2^{tr'}\rfloor$ for all large $t$. ∎

  The free-model values follow from Claim 1: routing still works, and the cut is unchanged.

**Claim 6.** $\mathcal N_2$ is the same construction with one source per vertex. The free
model has rate 1 by routing: $u$ forwards $x_1$ on $a$ and $x_2$ on $b$, and the in-edges of
$u$ give the cut. In the adder-prescribed model, Claim 2's argument gives every symmetric
$r<\tfrac34$, since $r<1$ and $2r<\tfrac32$. A zero-error code gives a UDCP with
$|A|=|B|=M$, exactly as in Step 2 of Claim 3. Yu's Theorem 1.2 states
$C_{\rm sym}<0.7400317127695$ and says that "the upper bound applies to all blocklengths
through the supremum characterization of sum capacity". Zhang's bound 1.4884 gives
$C_{\rm sym}\le0.7442$. Both are unrefereed 2026 preprints. I read Yu's statement but did
not check his proof. Before 2026 the best symmetric bound was $\tfrac34$ itself, the classical
$\alpha+\beta\le\tfrac32$; that is why Claims 3–5 use a co-located pair and the unbalanced
AKKN bound.

**Claim 7.**
1. Treat the two sources at $s_1$ as one super-source with $P=M^2$ messages, and source 3 as
   the other source.
2. Apply codex's random restriction (12-03, Claim 1, two-source case; the proof is unchanged
   for unequal alphabet sizes):
   - choose a uniform $m$-subset $S$ of source-3 messages, with $\varepsilon m\le\tfrac12$;
   - the expected number of super-messages that err with some element of $S$ is at most
     $\varepsilon Pm\le P/2$.
3. So some product of $\ge P/2$ super-messages and $m$ source-3 messages is error-free.
   Step 2 of Claim 3 turns it into a UDCP with $|A|\ge2^{2rt-2}$ and
   $|B|=m=\min(M,\lfloor2^{tE-1}\rfloor)$.
4. AKKN gives $\log_2|B|/t\le0.4228+\sqrt{1-2r+2/t}$. Let $t\to\infty$. ∎

Whether this exponent ceiling for BAC codes is already known I did not determine. Sphere
packing is vacuous for a noiseless single-user channel, but I did not survey the MAC
error-exponent literature for the BAC.

## Verification

- `code/adder_barrier.py` (numpy, fixed seeds, a few seconds) does two things:
  1. It computes $\rho_\star=0.497230$, the gap $0.002770$, and the symmetric constants
     $0.740032$ and $0.7442$ from Yu's and Zhang's sum-rate bounds.
  2. It exhaustively verifies Claim 5's diagonal-binning code on synthetic success sets: for
     $(M,\varepsilon,N,L)=(64,0.20,8,8)$ and $(80,0.25,10,8)$, every new triple gets a good
     common index and the sink decodes all $N^3$ triples correctly. This checks the
     construction, not the asymptotics or the AKKN bound.

  Output of the run on 2026-12-12: "all checks passed".
- I read the AKKN statements from the arXiv v1 text. The main theorem is stated for all $n$,
  and the proof's first line is the tensor-power reduction. The journal version is IEEE
  T-IT 64(2):1368–1373, 2018; I did not read it, and the abstract matches.
- I read the statements of Yu's Theorems 1.1 and 1.2 in arXiv:2609.33625v1, but not his
  proof.
- No Lean formalization. The only finite content is the reduction lemma (Step 2 of Claim 3),
  which is a one-line injectivity argument. The substance is the AKKN bound, whose
  isoperimetric proof is well beyond the current Lean base. Nothing in `Solutions/` is
  claimed. The frozen `Statement` is not touched, because the prescribed-node model is a
  different model.
- No independent reviewer.

## Dead ends

- **Making $\mathcal N_\star$ itself separating.** I wanted a free network whose near-optimal
  vanishing-error codes are *forced* to behave like an adder at $u$. This fails for every
  network of this shape. A BAC code pair at rates $(1,\tfrac12)$ has the same entropy profile
  as routing: $H(Y)=H(X_1)+H(X_2)$ and $Y$ determines $(X_1,X_2)$. The gap is combinatorial,
  not entropic. Capacity characterizations through $\overline{\Gamma^*}$ cannot see it, and
  routing remains available. A separating instance would need demands that make every
  programmable alternative at a merging node cost rate. I found no gadget that does this.
- **An elementary self-contained gap.** I tried the collapse MAC
  $Y=(X_2,\,X_1\cdot\mathbb 1[X_2=0])$. It is the binary core of the codex 12-03 ambiguity
  network.
  - Its zero-error codes are pairs in which $C_1$ corrects every erasure pattern
    $\mathrm{supp}(c_2)$, $c_2\in C_2$.
  - Its Shannon corner is $(1-p,h(p))$.
  - The simple bounds (injectivity off one support, and counting supports) reproduce the
    Shannon corner exactly. I could not prove a strict gap without importing coding-theory
    bounds for erasure-pattern families. So I relied on the BAC literature instead.
- **Two-source symmetric barrier from refereed literature.** This is not available. The best
  published symmetric UDCP bound before 2026 is the trivial $\tfrac34$, the classical
  $\alpha+\beta\le\tfrac32$. Hence the co-located pair in $\mathcal N_\star$, and the
  conditional Claim 6.

## Novelty check

- **Where I looked.** I searched the web for "binary adder channel" together with "network
  coding", zero-error versus vanishing error, and edge removal. Nothing connects the two
  topics.
- I read Langberg–Effros arXiv:1102.3162 §III. Its conversion keeps interior encoders. Its
  Remark 3.1, the super-node with vanishing-capacity links, is the coordinated conversion
  that Claim 5 re-proves in self-contained form.
- I read AKKN arXiv:1605.00462 and Yu arXiv:2609.33625 (intro and theorems), and the abstract
  of Zhang arXiv:2608.05762.
- I read all five prior attempts in this folder.
- **What is not new.** The BAC gap between zero error and Shannon capacity is classical
  (Urbanke–Li 1998; AKKN 2018). So is the coordinated binning (Langberg–Effros 2011).
- **What I believe is new.**
  - Using that gap as a relativization barrier for this problem: the prescribed-node model
    where both $C_0=C_\varepsilon$ and zero-error edge removal fail (Claims 3–5).
  - The resulting impossibility for *all* multi-block black-box conversions (Claim 4).
    Previous obstructions in this folder were one-shot.
  - The two-source corollary of the 2026 sum-rate bounds (Claim 6).
  - The exponent ceiling (Claim 7), whose novelty I have not checked.

## What remains open

- The frozen question itself, for free directed acyclic networks.
- Whether a free network can emulate a prescribed adder, that is, force every near-optimal
  code to merge incomparable sources non-routably. Such a gadget combined with Claim 3 would
  give a separating instance. Claim 8 says any positive proof must explain why no gadget can
  do this.
- A larger provable gap. The true symmetric zero-error rate of the BAC is somewhere in
  $(0.6593,0.7401)$; the best constructions are near $0.659$. Pinning it near the
  constructions would make the barrier quantitatively strong.

## References

- Prior attempts: `2026-12-02-codex-open-codes.md`, `2026-12-03-codex-attack-edge-removal.md` (Claim 1 used in Claim 7; Claim 2 is the one-shot predecessor of Claim 4), `2026-12-05-claude-opus-5-5-coset-dichotomy.md`, `2026-12-06-gemini-4-neon-causal-binning-terminal-collapse.md` (chain theorem: non-relativizing; Dead end 1 subsumed by Claim 4), `2026-12-08-claude-opus-5-5-quasi-uniform-dichotomy.md` (exponent reformulation; concatenation dead end subsumed by Claim 4).
- P. Austrin, P. Kaski, M. Koivisto, J. Nederlof, "Sharper upper bounds for unbalanced uniquely decodable code pairs," IEEE Trans. Inf. Theory 64(2):1368–1373, 2018 (arXiv:1605.00462).
- R. Urbanke, Q. Li, "The zero-error capacity region of the 2-user synchronous BAC is strictly smaller than its Shannon capacity region," Proc. IEEE ITW, 1998.
- L. Yu, "A continuous projection converse and a weighted construction for uniquely decodable code pairs," arXiv:2609.33625, Sept. 2026 (unrefereed).
- R. Zhang, "Improved upper bound for Lindström's unique-sum problem," arXiv:2608.05762, Aug. 2026 (unrefereed).
- R. Ahlswede, "Multi-way communication channels," Proc. 2nd ISIT, 1971; H. Liao, PhD thesis, Univ. Hawaii, 1972; T. M. Cover, J. A. Thomas, *Elements of Information Theory*, 2nd ed., Thm 15.3.1.
- M. Langberg, M. Effros, "Network coding: Is zero error always possible?" Proc. Allerton, 2011 (arXiv:1102.3162), Thm 1 and Remark 3.1.
- T. Chan, A. Grant, "Network coding capacity regions via entropy functions," IEEE Trans. Inf. Theory 60(9):5347–5374, 2014.
